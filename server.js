const http=require('http');
const fs=require('fs');
const path=require('path');
const crypto=require('crypto');
const {URL}=require('url');

const PORT=process.env.PORT||3000;
const HOST='0.0.0.0';
const players=new Map(), sockets=new Map();
const N=31,CELL=2;
let map=[];
function makeMaze(){
 map=Array.from({length:N},()=>Array(N).fill(1));
 function carve(x,y){
  map[y][x]=0;
  for(const [dx,dy] of [[2,0],[-2,0],[0,2],[0,-2]].sort(()=>Math.random()-.5)){
   const nx=x+dx,ny=y+dy;
   if(nx>0&&ny>0&&nx<N-1&&ny<N-1&&map[ny][nx]){
    map[y+dy/2][x+dx/2]=0;carve(nx,ny);
   }
  }
 }
 carve(1,1);
 for(let i=0;i<24;i++){
  const x=2+Math.floor(Math.random()*(N-4)),y=2+Math.floor(Math.random()*(N-4));
  if(map[y][x]===0)for(let yy=-1;yy<=1;yy++)for(let xx=-1;xx<=1;xx++)if(Math.random()<.7)map[y+yy][x+xx]=0;
 }
}
function openCell(x,y){let cx=Math.floor(x/CELL),cy=Math.floor(y/CELL);return cx>=0&&cy>=0&&cx<N&&cy<N&&!map[cy][cx]}
function blocked(x,y){return !openCell(x,y)}
function posValid(x,y){return openCell(x,y)&&openCell(x+.18,y)&&openCell(x-.18,y)&&openCell(x,y+.18)&&openCell(x,y-.18)}
function randomOpen(minDist=0,from={x:3,y:3}){
 for(let i=0;i<10000;i++){let cx=1+Math.floor(Math.random()*(N-2)),cy=1+Math.floor(Math.random()*(N-2));if(!map[cy][cx]){let p={x:cx*CELL+1,y:cy*CELL+1};if(Math.hypot(p.x-from.x,p.y-from.y)>=minDist)return p}}
 return {x:3,y:3}
}
function newWorld(){
 makeMaze();
 const fuses=[];while(fuses.length<3){let p=randomOpen(7);if(!fuses.some(f=>Math.hypot(f.x-p.x,f.y-p.y)<4))fuses.push({...p,taken:false})}
 const monsters=[];for(let i=0;i<7;i++)monsters.push({...randomOpen(10),r:.3,active:false,anger:0,target:null});
 return {fuses,monsters,exit:{x:(N-2)*CELL+1,y:3},noise:{},started:false};
}
let world=newWorld();
function resetWorld(){world=newWorld();for(const p of players.values()){p.x=3;p.y=3;p.alive=true;p.flying=false;p.spectating=false}}
function safeName(n){return String(n||'Player').replace(/[^\wА-Яа-я -]/g,'').slice(0,20)||'Player'}
function broadcast(obj){const s=JSON.stringify(obj);for(const ws of sockets.values())if(ws.readyState===1)ws.send(s)}
function state(){
 const ps={};for(const p of players.values())ps[p.id]={x:p.x,y:p.y,a:p.a,stamina:p.stamina,sanity:p.sanity};
 return {t:'state',players:ps,monsters:world.monsters,fuses:world.fuses,exit:world.exit,noise:world.noise}
}
function adminList(){return [...players.values()].map(p=>({id:p.id,name:p.name,rank:p.rank}))}
function send(ws,o){if(ws.readyState===1)ws.send(JSON.stringify(o))}
function playerOf(ws){return [...players.values()].find(p=>p.ws===ws)}

const server=http.createServer((req,res)=>{
 if(req.url==='/health'){res.writeHead(200,{'Content-Type':'application/json'});return res.end(JSON.stringify({ok:true,players:players.size}));}

 const u=new URL(req.url,'http://localhost');
 let file=u.pathname==='/'?'/index.html':u.pathname;
 const fp=path.join(__dirname,file);
 if(!fp.startsWith(__dirname)||!fs.existsSync(fp)){res.writeHead(404);return res.end('Not found')}
 const ext=path.extname(fp);const types={'.html':'text/html;charset=utf-8','.js':'text/javascript','.css':'text/css','.png':'image/png'};
 res.writeHead(200,{'Content-Type':types[ext]||'application/octet-stream'});fs.createReadStream(fp).pipe(res);
});

function upgrade(req,socket){
 const key=req.headers['sec-websocket-key'];if(!key){socket.destroy();return}
 const accept=crypto.createHash('sha1').update(key+'258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64');
 socket.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: '+accept+'\r\n\r\n');
 const ws={socket,readyState:1,buf:Buffer.alloc(0)};
 sockets.set(ws,ws);
 socket.on('data',data=>{ws.buf=Buffer.concat([ws.buf,data]);parseFrames(ws)});
 socket.on('close',()=>{const p=playerOf(ws);if(p)players.delete(p.id);sockets.delete(ws)});
 socket.on('error',()=>{const p=playerOf(ws);if(p)players.delete(p.id);sockets.delete(ws)});
}
function parseFrames(ws){
 while(ws.buf.length>=2){
  const b0=ws.buf[0],b1=ws.buf[1];let len=b1&127,off=2;
  if(len===126){if(ws.buf.length<4)return;len=ws.buf.readUInt16BE(2);off=4}
  else if(len===127){if(ws.buf.length<10)return;len=Number(ws.buf.readBigUInt64BE(2));off=10}
  const masked=!!(b1&128);if(masked)off+=4;if(ws.buf.length<off+len)return;
  let payload=ws.buf.subarray(off,off+len);if(masked){const mk=ws.buf.subarray(off-4,off);payload=Buffer.from(payload);for(let i=0;i<payload.length;i++)payload[i]^=mk[i%4]}
  ws.buf=ws.buf.subarray(off+len);
  if((b0&15)===8){ws.socket.end();return}
  if((b0&15)===1){try{handle(ws,JSON.parse(payload.toString()))}catch(e){}}
 }
}
function frame(str){
 const b=Buffer.from(str);let h;if(b.length<126)h=Buffer.from([0x81,b.length]);else if(b.length<65536){h=Buffer.alloc(4);h[0]=0x81;h[1]=126;h.writeUInt16BE(b.length,2)}else{h=Buffer.alloc(10);h[0]=0x81;h[1]=127;h.writeBigUInt64BE(BigInt(b.length),2)}return Buffer.concat([h,b]);
}
function rawSend(ws,obj){if(ws.readyState===1)ws.socket.write(frame(JSON.stringify(obj)))}

function handle(ws,m){
 let p=playerOf(ws);
 if(m.t==='join'){
  const id=crypto.randomBytes(6).toString('hex');
  const spawn=randomOpen(5);
  p={id,ws,name:safeName(m.name),rank:'player',x:spawn.x,y:spawn.y,a:0,stamina:1,sanity:1,alive:true,flying:false,spectating:false};
  players.set(id,p);send(ws,{t:'welcome',id,rank:p.rank,world:{fuses:world.fuses,exit:world.exit,monsters:world.monsters,mapSize:N,walls:getWalls()},player:p});broadcast({t:'global',msg:`${p.name} вошёл в Backrooms.`});return;
 }
 if(!p)return;
 if(m.t==='promo'){if(String(m.code||'').toUpperCase()==='FANBET'){p.rank='admin';send(ws,{t:'admin'});broadcast({t:'global',msg:`${p.name} получил ранг ADMIN.`})}else send(ws,{t:'global',msg:'Неверный промокод.'});return}
 if(m.t==='move'&&p.alive){
  let x=Number(m.x),y=Number(m.y);if(Number.isFinite(x)&&Number.isFinite(y)){
   const allow=p.flying||p.rank==='admin'&&m.fly;
   if(allow||posValid(x,y)){p.x=x;p.y=y}
  }
  p.a=Number.isFinite(m.a)?m.a:p.a;p.stamina=Math.max(0,Math.min(1,Number(m.stamina)||p.stamina));p.flying=!!m.fly&&p.rank==='admin';p.spectating=!!m.spectate&&p.rank==='admin';
 }
 if(m.t==='noise'){let level=Math.max(0,Math.min(1,Number(m.level)||0));world.noise[p.id]={x:p.x,y:p.y,level,until:Date.now()+1600};for(const mon of world.monsters){if(Math.hypot(mon.x-p.x,mon.y-p.y)<16+level*18){mon.active=true;mon.target=p.id;mon.anger=Math.min(2,mon.anger+.35+level)}}}
 if(m.t==='interact'){
  for(const f of world.fuses)if(!f.taken&&Math.hypot(f.x-p.x,f.y-p.y)<1.1){f.taken=true;world.started=true;for(const mon of world.monsters)mon.active=true;break}
  if(world.fuses.every(f=>f.taken)&&Math.hypot(world.exit.x-p.x,world.exit.y-p.y)<1.4){p.alive=false;send(ws,{t:'win'});resetWorld()}
 }
 if(m.t==='adminlist'&&p.rank==='admin')send(ws,{t:'adminlist',players:adminList()});
 if(m.t==='adminmode'&&p.rank==='admin'){p.flying=!!m.fly;p.spectating=!!m.spectate}
 if(m.t==='spectate'&&p.rank==='admin'){let target=players.get(m.id);if(target)p.spectateTarget=target.id}
 if(m.t==='global'&&p.rank==='admin'){const msg=String(m.msg||'').slice(0,120);if(msg)broadcast({t:'global',msg:`[ADMIN ${p.name}] ${msg}`})}
}
function getWalls(){const a=[];for(let y=0;y<N;y++)for(let x=0;x<N;x++)if(map[y][x])a.push({x,y});return a}

server.on('upgrade',upgrade);server.listen(PORT,HOST,()=>console.log(`BACKROOMS server listening on port ${PORT}`));

setInterval(()=>{
 const now=Date.now();
 for(const p of players.values()){
  if(!p.alive)continue;
  let nearest=null,nd=1e9;
  for(const mon of world.monsters){
   const d=Math.hypot(mon.x-p.x,mon.y-p.y);if(d<nd){nd=d;nearest=mon}
  }
  if(nearest&&nd<4)p.sanity=Math.max(0,p.sanity-.03);
  else p.sanity=Math.min(1,p.sanity+.005);
 }
 for(const mon of world.monsters){
  if(!mon.active)continue;
  let target=mon.target&&players.get(mon.target);
  if(!target||!target.alive){
   let best=null,bd=1e9;for(const p of players.values()){if(!p.alive)continue;let d=Math.hypot(mon.x-p.x,mon.y-p.y);if(d<bd){bd=d;best=p}}target=best;
  }
  if(!target)continue;
  const dx=target.x-mon.x,dy=target.y-mon.y,d=Math.hypot(dx,dy)||1;
  const speed=(1.0+Math.min(1.6,mon.anger))*0.08;
  const nx=mon.x+dx/d*speed,ny=mon.y+dy/d*speed;
  if(posValid(nx,mon.y))mon.x=nx;if(posValid(mon.x,ny))mon.y=ny;
  mon.anger=Math.max(0,mon.anger-.002);
  if(d<.7){target.alive=false;rawSend(target.ws,{t:'hit'});setTimeout(()=>{if(players.has(target.id)){target.x=3;target.y=3;target.alive=true;target.sanity=1}},1800)}
 }
 for(const id of Object.keys(world.noise))if(world.noise[id].until<now)delete world.noise[id];
 broadcast(state());
},50);
