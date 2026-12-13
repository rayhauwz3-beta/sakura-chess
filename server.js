'use strict';
const http=require('http'),fs=require('fs'),path=require('path'),crypto=require('crypto'),zlib=require('zlib');
const PORT=process.env.PORT||3000,HOST='0.0.0.0',PUBLIC=path.join(__dirname,'public');
const DIRS=[[1,0],[-1,0],[0,1],[0,-1],[1,-1],[-1,1]];
const key=(i,j)=>i+','+j, parse=k=>k.split(',').map(Number);
const cells=[];for(let i=0;i<9;i++)for(let j=0;j<9;j++)cells.push([i,j]);
const inBoard=(i,j)=>i>=0&&i<9&&j>=0&&j<9;
const camp={pink:cells.filter(([i,j])=>i+j<5).map(([i,j])=>key(i,j)),blue:cells.filter(([i,j])=>i+j>11).map(([i,j])=>key(i,j))};
const target={pink:camp.blue,blue:camp.pink}, NAMES={pink:'粉紅棋士',blue:'粉藍棋士'};
let board,phase='lobby',turn='pink',moveNo=0,winner=null,winReason='',phaseEndsAt=0,gameNo=0,turnStartedAt=0,timeoutCounted=false,lastMove=null,moveEvent=null,moveEvents=[],moveSeq=0,aiAt=0;
let seats={pink:{type:'empty',token:null},blue:{type:'empty',token:null}};
let timeouts={pink:0,blue:0},players=new Map(),chat=[],voices=[],seq=0,settleChecked='';
const now=()=>Date.now();
function resetBoard(){board={};camp.pink.forEach(k=>board[k]='pink');camp.blue.forEach(k=>board[k]='blue');moveNo=0;turn='pink';timeouts={pink:0,blue:0};winner=null;winReason='';lastMove=null;moveEvent=null;moveEvents=[];settleChecked='';turnStartedAt=now();timeoutCounted=false;}
resetBoard();
function arrived(c){return target[c].filter(k=>board[k]===c).length;}
function antiBlockWin(c){return target[c].every(k=>board[k])&&target[c].some(k=>board[k]===c);}
function legalPaths(c){
  const out=[];
  for(const k of Object.keys(board))if(board[k]===c){
    const [i,j]=parse(k);
    for(const [di,dj] of DIRS){const ni=i+di,nj=j+dj;if(inBoard(ni,nj)&&!board[key(ni,nj)])out.push([k,key(ni,nj)]);}
    // jump chains BFS
    const seen=new Set([k]),q=[[k]];
    while(q.length){const p=q.shift(),[ci,cj]=parse(p[p.length-1]);
      for(const [di,dj] of DIRS){const mi=ci+di,mj=cj+dj,ni=ci+2*di,nj=cj+2*dj,nk=key(ni,nj);
        if(inBoard(ni,nj)&&board[key(mi,mj)]&&!board[nk]&&!seen.has(nk)){seen.add(nk);const np=[...p,nk];out.push(np);q.push(np);}}}
  }
  return out;
}
function validPath(c,p){
  if(!Array.isArray(p)||p.length<2||p.length>20||board[p[0]]!==c)return false;
  if(new Set(p).size!==p.length)return false;
  for(let x=1;x<p.length;x++)if(!inBoard(...parse(p[x]))||board[p[x]])return false;
  const d=p.slice(1).map((k,x)=>{const a=parse(p[x]),b=parse(k);return [b[0]-a[0],b[1]-a[1]];});
  const isStep=d.length===1&&DIRS.some(([a,b])=>a===d[0][0]&&b===d[0][1]);
  const isJump=d.every(([a,b])=>DIRS.some(([x,y])=>2*x===a&&2*y===b)&&board[key(parse(p[0])[0],parse(p[0])[1])]!==undefined);
  if(isStep)return true;
  if(!isJump)return false;
  // midpoints occupied in original board (moving marble vacates start only)
  for(let x=0;x<d.length;x++){const a=parse(p[x]);if(!board[key(a[0]+d[x][0]/2,a[1]+d[x][1]/2)])return false;}
  return true;
}
function endGame(w,reason){if(phase!=='battle')return;winner=w;winReason=reason;phase='report';phaseEndsAt=0;for(const p of players.values())p.vote=null;} // report has no time limit: players may stay and chat, or leave
function settle(){
  if(phase!=='battle')return;
  for(const c of ['pink','blue'])if(antiBlockWin(c))return endGame(c,'目標營地全部位置填滿（對方波子計作已填），防封死規則判勝');
  if(moveNo>=360){const a=arrived('pink'),b=arrived('blue');return endGame(a===b?(turn==='pink'?'blue':'pink'):(a>b?'pink':'blue'),'步數上限判定');}
  const k=gameNo+':'+moveSeq+':'+turn;if(k===settleChecked)return;settleChecked=k; // no-move scan once per move, not every tick
  if(!legalPaths(turn).length)endGame(turn==='pink'?'blue':'pink','無路可走');
}
function moveAnimMs(p){const seg=p.length-1,a=parse(p[0]),b=parse(p[1]),jump=Math.abs(b[0]-a[0])+Math.abs(b[1]-a[1])>1;
  return jump?Math.round(seg*Math.max(150,Math.min(320,1400/seg))):340;}
function applyMove(c,p){
  delete board[p[0]];board[p[p.length-1]]=c;lastMove=p;moveNo++;
  const a=parse(p[0]),b=parse(p[1]),kind=(Math.abs(b[0]-a[0])+Math.abs(b[1]-a[1])>1)?'jump':'step';
  // Broadcast the full path (with a monotonic seq) so every client — mover,
  // opponent and spectators — can replay the same hop-by-hop animation.
  moveEvent={seq:++moveSeq,gameNo,moveNo,color:c,path:[...p],kind,durationMs:moveAnimMs(p),at:now(),board:cells.map(([i,j])=>board[key(i,j)]?board[key(i,j)][0].toUpperCase():'.').join('')};
  moveEvents=[...moveEvents,moveEvent].slice(-6);
  turn=c==='pink'?'blue':'pink';turnStartedAt=now();timeoutCounted=false;
  aiAt=now()+moveEvent.durationMs+300; // let the mover's animation finish before the computer replies
  settle();
}
function aiMove(){
  const c=turn,paths=legalPaths(c);if(!paths.length)return settle();
  const strength=Math.min(1,moveNo/70); // grows stronger
  let best=null,bs=-1e18;
  for(const p of paths){
    const from=parse(p[0]),to=parse(p[p.length-1]);
    const prog=c==='pink'?(to[0]+to[1])-(from[0]+from[1]):(from[0]+from[1])-(to[0]+to[1]);
    let s=prog*18+(p.length-1)*13;
    if(target[c].includes(p[p.length-1]))s+=55;
    if(camp[c].includes(p[0])&&!camp[c].includes(p[p.length-1]))s+=moveNo>25?42:14; // evacuate, anti-block
    if(camp[c].includes(p[p.length-1])&&moveNo>20)s-=45;
    // fill deepest target holes first
    if(target[c].includes(p[p.length-1]))s+=(c==='pink'?(to[0]+to[1]-12):(4-(to[0]+to[1])))*7;
    s+=(Math.random()*(1-strength)*46);
    if(s>bs){bs=s;best=p;}
  }
  if(best)applyMove(c,best);
}
function queueList(){return [...players.values()].filter(p=>p.role==='spectator').sort((a,b)=>a.joinedAt-b.joinedAt);}
function startBattle(){resetBoard();phase='battle';phaseEndsAt=0;gameNo++;aiAt=now()+650;for(const p of players.values())p.vote=null;}
function clearChatForNewGame(){chat=[];voices=[];for(const p of players.values()){p.chatAfter=seq;p.voiceAfter=seq;p.vote=null;}}
// A seated player left after the game ended: immediately start a fresh game for whoever remains.
// Remaining human keeps their side; queued spectators fill empty seats first (in queue order), computer fills last.
function restartAfterLeave(remaining){
  const remainingSide=remaining&&(remaining.role==='pink'||remaining.role==='blue')?remaining.role:null;
  seats={pink:{type:'empty',token:null},blue:{type:'empty',token:null}};
  if(remainingSide&&players.has(remaining.token)){remaining.pref=remainingSide;seatHuman(remaining,remainingSide);}
  for(const p of queueList()){
    if(!players.has(p.token)||p.role!=='spectator')continue;
    const other=p.pref==='pink'?'blue':'pink';
    const side=seats[p.pref].type==='empty'?p.pref:(seats[other].type==='empty'?other:null);
    if(!side)break;
    p.pref=side;seatHuman(p,side);
  }
  const humans=['pink','blue'].filter(c=>seats[c].type==='human');
  clearChatForNewGame(); // consistent with logout clearing: new game starts from the initial chat line
  if(humans.length===2)startBattle();
  else if(humans.length===1){seats[humans[0]==='pink'?'blue':'pink']={type:'computer',token:null};startBattle();}
  else{seats={pink:{type:'empty',token:null},blue:{type:'empty',token:null}};phase='lobby';resetBoard();}
}
function seatHuman(p,side){seats[side]={type:'human',token:p.token};p.role=side;}
function cleanup(){
  const t=now();
  for(const [tok,p] of [...players]){
    const hasSse=[...sse].some(c=>c.token===tok);
    const disconnected=p.disconnectedAt&&t-p.disconnectedAt>20000;
    const silent=!hasSse&&t-p.lastSeen>90000;
    if(disconnected||silent)removePlayer(tok,false);
  }
}
function removePlayer(tok,explicit=true){
  const p=players.get(tok);if(!p)return;players.delete(tok);
  for(const c of [...sse])if(c.token===tok){try{c.res.end();}catch(e){}sse.delete(c);}
  if(p.role==='pink'||p.role==='blue'){
    const other=p.role==='pink'?'blue':'pink';
    seats[p.role]={type:'empty',token:null};
    if(phase==='report'){
      // Game already ended: one side leaving ends the stay immediately and restarts for the remaining player.
      const remaining=seats[other].type==='human'?players.get(seats[other].token):null;
      restartAfterLeave(remaining||null);
    }else if(phase==='battle'){
      if(seats[other].type==='human')endGame(other,explicit?'對方登出認輸':'對方斷線離開');
      else{seats={pink:{type:'empty',token:null},blue:{type:'empty',token:null}};phase='lobby';resetBoard();}
    }else if(phase==='waiting'||phase==='lobby'){
      seats={pink:{type:'empty',token:null},blue:{type:'empty',token:null}};phase='lobby';resetBoard();
    }
  }
  if(phase==='lobby'&&!['pink','blue'].some(c=>seats[c].type==='human'))
    seats={pink:{type:'empty',token:null},blue:{type:'empty',token:null}};
  if(players.size===0){chat=[];voices=[];seats={pink:{type:'empty',token:null},blue:{type:'empty',token:null}};phase='lobby';resetBoard();}
}
function trySeat(p,mode){
  const pref=p.pref,other=pref==='pink'?'blue':'pink';
  if(mode==='spectate'||phase==='report'){p.role='spectator';return;}
  // stale disconnected holder of chosen side: allow takeover after short grace
  if(seats[pref].type==='human'){
    const holder=players.get(seats[pref].token);
    if(holder&&holder.token!==p.token&&holder.disconnectedAt&&now()-holder.disconnectedAt>8000)removePlayer(holder.token,false);
  }
  if(phase==='report'){p.role='spectator';return;}
  if(seats[pref].type==='human'){p.role='spectator';return;}
  const replacingComputer=seats[pref].type==='computer'&&phase==='battle';
  seatHuman(p,pref);
  if(seats[other].type==='human'){
    if(phase==='battle'){turnStartedAt=now();timeoutCounted=false;}
    else startBattle();
  }else if(mode==='computer'){
    seats[other]={type:'computer',token:null};
    if(!replacingComputer)startBattle();else{turnStartedAt=now();timeoutCounted=false;}
  }else{ // wait for human: no computer seat may linger
    seats[other]={type:'empty',token:null};phase='waiting';resetBoard();
  }
}
function join(body){
  cleanup();
  const pref=body.side==='blue'?'blue':'pink',mode=['computer','wait','spectate'].includes(body.mode)?body.mode:'computer';
  const clientId=/^[A-Za-z0-9_-]{8,80}$/.test(String(body.clientId||''))?String(body.clientId):null;
  if(clientId){
    const existing=[...players.values()].find(x=>x.clientId===clientId);
    if(existing){ // refresh / reconnect resumes same seat, never duplicates
      existing.lastSeen=now();existing.disconnectedAt=0;
      if(existing.role==='spectator'&&mode!=='spectate'){existing.pref=pref;existing.intent=mode;trySeat(existing,mode);}
      return existing;
    }
  }
  const p={token:crypto.randomUUID(),clientId,role:'spectator',pref,intent:mode,joinedAt:now(),lastSeen:now(),disconnectedAt:0,chatAfter:seq,voiceAfter:seq,vote:null,chatAt:0,voiceAt:0};
  players.set(p.token,p);
  trySeat(p,mode);
  return p;
}
function nextGame(){const seated=['pink','blue'].filter(c=>seats[c].type==='human').map(c=>players.get(seats[c].token)).filter(Boolean);restartAfterLeave(seated[0]||null);}
function tick(){
  const t=now(),before=phase+'|'+moveNo+'|'+winner+'|'+timeouts.pink+','+timeouts.blue;
  if(phase==='battle'){
    settle();
    if(phase==='battle'&&seats[turn].type==='computer'&&t>=aiAt)aiMove();
    else if(phase==='battle'&&seats[turn].type==='human'){
      const el=(t-turnStartedAt)/1000;
      if(el>=30&&!timeoutCounted){timeoutCounted=true;timeouts[turn]++;if(timeouts[turn]>=2)endGame(turn==='pink'?'blue':'pink','超時兩次判輸');}
      if(phase==='battle'&&el>=45)endGame(turn==='pink'?'blue':'pink','單步超時45秒判輸');
    }
  }
  // report: no time limit, no auto-advance. Staying players chat; a seated player leaving restarts at once.
  if(before!==phase+'|'+moveNo+'|'+winner+'|'+timeouts.pink+','+timeouts.blue)broadcast(); // computer move / timeout reaches clients at once
}
setInterval(()=>{try{tick();}catch(e){console.error(e);}},200);
setInterval(()=>{try{cleanup();broadcast();}catch(e){}},1000); // actions/tick broadcast immediately; this is only the clock/heartbeat refresh
function snapshot(p){
  const q=queueList(),qi=p?q.findIndex(x=>x.token===p.token):-1;
  const latestChat=p?chat.filter(m=>m.seq>p.chatAfter).slice(-1):[];
  const latestVoice=p?voices.filter(v=>v.seq>p.voiceAfter&&v.token!==p.token).slice(-3):[];
  return {ok:true,phase,turn,moveNo,winner,winReason,phaseEndsAt,gameNo,serverTime:now(),
    board:cells.map(([i,j])=>board[key(i,j)]?board[key(i,j)][0].toUpperCase():'.').join(''),
    seats:Object.fromEntries(['pink','blue'].map(c=>{const sp=seats[c].type==='human'?players.get(seats[c].token):null;return[c,{type:seats[c].type,stay:!!(sp&&sp.vote==='stay'),name:NAMES[c]+(seats[c].type==='computer'?'・電腦':seats[c].type==='empty'?'・空位':'')}];})),
    arrived:{pink:arrived('pink'),blue:arrived('blue')},timeouts,
    clock:phase==='battle'?Math.max(0,45-(now()-turnStartedAt)/1000):null,
    me:p?{role:p.role,pref:p.pref,intent:p.intent||'spectate',queue:qi>=0?qi+1:0,vote:p.vote}:null,
    spectators:q.length,lastMove,moveEvent,moveEvents,chat:latestChat,voices:latestVoice};
}
const sse=new Set();
function broadcast(){for(const c of [...sse]){const p=players.get(c.token);if(!p){sse.delete(c);try{c.res.end();}catch(e){}continue;}if(c.res.writableLength>1048576){sse.delete(c);try{c.res.end();}catch(e){}continue;}try{c.res.write('event: state\ndata: '+JSON.stringify(snapshot(p))+'\n\n');}catch(e){sse.delete(c);}}}
function sendJson(req,res,status,obj){const body=JSON.stringify(obj),h={'Content-Type':'application/json; charset=utf-8','Cache-Control':'no-store','Vary':'Accept-Encoding','X-Content-Type-Options':'nosniff'};
  if(/gzip/.test(req.headers['accept-encoding']||'')&&body.length>4096){const gz=zlib.gzipSync(body,{level:1});h['Content-Encoding']='gzip';h['Content-Length']=gz.length;res.writeHead(status,h);return res.end(gz);}
  h['Content-Length']=Buffer.byteLength(body);res.writeHead(status,h);res.end(body);}
function readBody(req){return new Promise((resolve,reject)=>{let d='',size=0;const to=setTimeout(()=>{reject(Object.assign(new Error('timeout'),{status:408}));req.destroy();},8000);
  req.on('data',c=>{size+=c.length;if(size>524288){clearTimeout(to);reject(Object.assign(new Error('too large'),{status:413}));req.destroy();}d+=c;});
  req.on('end',()=>{clearTimeout(to);try{resolve(d?JSON.parse(d):{});}catch(e){reject(Object.assign(new Error('bad json'),{status:400}));}});
  req.on('error',e=>{clearTimeout(to);reject(e);});});}
const staticCache=new Map();
function serveStatic(req,res,file){
  const full=path.join(PUBLIC,file);let e=staticCache.get(full);
  if(!e){try{const data=fs.readFileSync(full);e={data,gz:zlib.gzipSync(data,{level:6}),etag:'"'+crypto.createHash('sha1').update(data).digest('hex')+'"'};staticCache.set(full,e);}catch(err){return sendJson(req,res,404,{ok:false,error:'not_found'});}}
  const h={'Content-Type':'text/html; charset=utf-8','Cache-Control':'no-cache','Vary':'Accept-Encoding','ETag':e.etag,'X-Content-Type-Options':'nosniff','Referrer-Policy':'no-referrer'};
  if(req.headers['if-none-match']===e.etag){res.writeHead(304,h);return res.end();}
  if(/gzip/.test(req.headers['accept-encoding']||'')){h['Content-Encoding']='gzip';h['Content-Length']=e.gz.length;res.writeHead(200,h);return res.end(e.gz);}
  h['Content-Length']=e.data.length;res.writeHead(200,h);res.end(e.data);
}

// Threads/social link preview cover (1200x630). Embedded as a fallback so the
// public /og-cover.jpg route also works when deployment uploads text files only.
const OG_COVER_B64=
  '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'+
  'wTRrNOWy3IUSLQiWhOVTSmom5muVw860vG431w1XfTDRdXmXNkDFEFl1nSaXla63lca1lZbhrQgbRTEJTl2MQjAAGIYiGhJxcznWfTEwZ9uTiZ68nms94ji6'+
  'eNeT7H436Xx+/wCjXL6/D0+P3Rlvz7zS56vKdY1XPe4tjBOnKdSOjLCXfPS6K5TNF0Z6l449mbya3yam/NdmO8zGfPtzy3UdRfhxXXJ2LtvTh+Y9fx98e7p5'+
  'Oj1eLWZneGoUut4acuvRrz68evRpjpy6aVDzqklTkkcqbHJI5EKWlmaSwNImFjaYAKhiyUIgJAEDRNU4oolzTkU0kKa5AMadxRrrhqbXldaOGyyS5oksus6T'+
  'S8bjW8aXd5UuryZqZuNDN1o82W4aWS6py0YhGIoFKODPWVlWXTnOZn25GajrzcKN5nk6OXOub6/4/wC98nu6+7TXzenmNTXLjz7PNhLozwqKvrrq87t8jXs7'+
  'tuas+Tu87u8nXr79PM6ceTt4u/yt+vvz8rux5e3Hq8zfq6cODvz5OnPt8zXqHw9/PzYZdG3PD8XeO2OXu29Dprk6c9OfT5HyvqPlPR5e7fk39Pi2mZ3mlJnW'+
  'l53y6bbYa8eu+mOmN6vN5uiklciUlpFNKxKioWiM1ojNaJMy1UlCIbWWxUqIlUSwrmEmKNCsSVpTK1KmsgXPq3NWXplomumdpbVWIYzI5sbgs0rGjasal3eN'+
  'Ls8ajV5NdXk41edVpWdpTTG0IxFjSnWXJOsGbz3lY1lvE5Vl0wocbypqbMufpwmuT7j4n6Lye37Ty8t/L7vWH0Xhy5egWeFfq+Tmc/H0uvOw9Dr7+lcf0nhr'+
  'wY9myXl9F4p5+G+yuPp/ITysH1rOn0vkp5OGvRGPoXl5+G3P5l9M31a9XbGWu3TLzdudcunz3w32Xxfq83Xtz7+nx6IdiorNdl43Wk3jV1Dl0ebzrQzeNWS8'+
  '7aHCG7EU7INCslqjKdlZitQyNBM3YQWLC0UsK1Ga0mWFaIVK1S5gklRKVkk5ei3F3N6RpJppnqVSoRS1mJqLlSTZTzaa1jUu1Y0a1k5dXm10rOo1rO10uLiq'+
  'TGCQROsOVPTm5UdebzefTCyrLWZzcWJMmpVuaww68JeH6j5v7Dz+quD6/m83q8P2q8zE6vY8c1r3Ofl9Fj53f0PK1yjl9Xz7qvPjr7eu6+h8Vyz4ctL06r9/'+
  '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'+
  'JUSJEiRIkqVKn//Z';
let ogCoverCache=null;
function serveOgCover(req,res){
  if(!ogCoverCache){
    let data;
    try{data=fs.readFileSync(path.join(PUBLIC,'og-cover.jpg'));}
    catch(e){data=Buffer.from(OG_COVER_B64,'base64');}
    ogCoverCache={data,etag:'"'+crypto.createHash('sha1').update(data).digest('hex')+'"'};
  }
  const h={'Content-Type':'image/jpeg','Content-Length':ogCoverCache.data.length,
    'Cache-Control':'public, max-age=86400, stale-while-revalidate=604800',
    'ETag':ogCoverCache.etag,'X-Content-Type-Options':'nosniff'};
  if(req.headers['if-none-match']===ogCoverCache.etag){res.writeHead(304,h);return res.end();}
  res.writeHead(200,h);
  return res.end(req.method==='HEAD'?undefined:ogCoverCache.data);
}
async function handle(req,res){
  try{
    const url=new URL(req.url,'http://localhost');
    if(url.pathname==='/healthz')return sendJson(req,res,200,{ok:true,game:'櫻花棋下',phase,players:players.size,uptime:Math.round(process.uptime())});
    if(url.pathname==='/api/events'){
      const p=players.get(url.searchParams.get('token')||'');if(!p)return sendJson(req,res,401,{ok:false,error:'session_expired'});
      res.writeHead(200,{'Content-Type':'text/event-stream','Cache-Control':'no-cache','Connection':'keep-alive','X-Accel-Buffering':'no'});
      const c={res,token:p.token};sse.add(c);p.lastSeen=now();p.disconnectedAt=0;res.write('retry: 1500\nevent: state\ndata: '+JSON.stringify(snapshot(p))+'\n\n');
      const hb=setInterval(()=>{try{res.write(': hb\n\n');}catch(e){clearInterval(hb);}},15000);
      req.on('close',()=>{clearInterval(hb);sse.delete(c);const q=players.get(c.token);if(q&&![...sse].some(x=>x.token===c.token))q.disconnectedAt=now();});return;
    }
    if(url.pathname==='/api/ping'){const p=players.get(url.searchParams.get('token')||'');if(!p)return sendJson(req,res,401,{ok:false,error:'session_expired'});p.lastSeen=now();p.disconnectedAt=0;const ack=Number(url.searchParams.get('voiceAck'));if(Number.isFinite(ack))p.voiceAfter=Math.max(p.voiceAfter,ack);return sendJson(req,res,200,{ok:true});}
    if(url.pathname==='/api/state'){const p=players.get(url.searchParams.get('token')||'');if(!p)return sendJson(req,res,401,{ok:false,error:'session_expired'});p.lastSeen=now();const ack=Number(url.searchParams.get('voiceAck'));if(Number.isFinite(ack))p.voiceAfter=Math.max(p.voiceAfter,ack);tick();return sendJson(req,res,200,snapshot(p));}
    if(req.method==='POST'&&url.pathname.startsWith('/api/')){
      const body=await readBody(req);
      if(url.pathname==='/api/join'){const p=join(body);return sendJson(req,res,200,{ok:true,token:p.token,me:snapshot(p).me});}
      const p=players.get(String(body.token||''));if(!p)return sendJson(req,res,401,{ok:false,error:'session_expired'});p.lastSeen=now();tick();
      if(url.pathname==='/api/move'){
        if(phase!=='battle'||p.role!==turn||seats[turn].type!=='human')return sendJson(req,res,409,{ok:false,error:'not_your_turn'});
        if(!validPath(p.role,body.path))return sendJson(req,res,400,{ok:false,error:'illegal_move'});
        applyMove(p.role,body.path);broadcast();return sendJson(req,res,200,{ok:true});
      }
      if(url.pathname==='/api/chat'){
        const text=String(body.text||'').trim().slice(0,120);if(!text)return sendJson(req,res,400,{ok:false,error:'empty'});
        if(now()-p.chatAt<800)return sendJson(req,res,429,{ok:false,error:'rate_limited'});p.chatAt=now();
        if(phase==='report'&&(p.role==='pink'||p.role==='blue'))p.vote='stay';chat.push({seq:++seq,name:p.role==='spectator'?'觀戰者':NAMES[p.role],role:p.role,text,at:now()});chat=chat.slice(-30);broadcast();return sendJson(req,res,200,{ok:true});
      }
      if(url.pathname==='/api/voice'){
        const data=String(body.data||''),mime=String(body.mime||'audio/webm');
        if(!/^audio\//.test(mime)||data.length<100||data.length>450000||!/^[A-Za-z0-9+/=]+$/.test(data))return sendJson(req,res,400,{ok:false,error:'bad_voice'});
        if(now()-p.voiceAt<1200)return sendJson(req,res,429,{ok:false,error:'rate_limited'});p.voiceAt=now();
        if(phase==='report'&&(p.role==='pink'||p.role==='blue'))p.vote='stay';voices.push({seq:++seq,token:p.token,name:p.role==='spectator'?'觀戰者':NAMES[p.role],role:p.role,mime,data,at:now()});voices=voices.slice(-10);broadcast();return sendJson(req,res,200,{ok:true});
      }
      if(url.pathname==='/api/vote'){if(p.role!=='pink'&&p.role!=='blue')return sendJson(req,res,409,{ok:false,error:'not_seated'});if(body.choice==='leave'){removePlayer(p.token);}else if(body.choice==='stay'||body.choice==='continue'){if(phase==='report')p.vote='stay';}broadcast();return sendJson(req,res,200,{ok:true});} // stay/continue = stay and chat (no time limit), leave = leave now
      if(url.pathname==='/api/resign'){if(phase==='battle'&&(p.role==='pink'||p.role==='blue'))endGame(p.role==='pink'?'blue':'pink','認輸');broadcast();return sendJson(req,res,200,{ok:true});}
      if(url.pathname==='/api/leave'){removePlayer(p.token);broadcast();return sendJson(req,res,200,{ok:true});}
      return sendJson(req,res,404,{ok:false,error:'not_found'});
    }
    if(url.pathname==='/og-cover.jpg')return serveOgCover(req,res);
    if(url.pathname==='/'||url.pathname==='/index.html')return serveStatic(req,res,'index.html');
    return sendJson(req,res,404,{ok:false,error:'not_found'});
  }catch(e){console.error(e);if(!res.headersSent)sendJson(req,res,e.status||400,{ok:false,error:'bad_request'});}
}
const server=http.createServer(handle);server.headersTimeout=10000;server.requestTimeout=15000;server.keepAliveTimeout=5000;
if(require.main===module)server.listen(PORT,HOST,()=>console.log(`櫻花棋下 listening on http://${HOST}:${PORT}`));
module.exports={server,_test:{join,snapshot,legalPaths,validPath,applyMove,setBoard:b=>{board={...b};},getState:()=>({phase,winner,board,seats,players,chat}),reset:()=>{players.clear();chat=[];voices=[];seats={pink:{type:'empty',token:null},blue:{type:'empty',token:null}};phase='lobby';gameNo=0;resetBoard();},setPhase:p=>phase=p,tick,cleanup,nextGame,removePlayer}};
