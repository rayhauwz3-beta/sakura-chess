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
  '/9j/4AAQSkZJRgABAQAAAQABAAD/2wBDAAQDAwQDAwQEBAQFBQQFBwsHBwYGBw4KCggLEA4RERAOEA8SFBoWEhMYEw8QFh8XGBsbHR0dERYgIh8cIhocHRz/'+
  '2wBDAQUFBQcGBw0HBw0cEhASHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBz/wgARCAJ2BLADASIAAhEBAxEB/8QA'+
  'GwAAAwADAQEAAAAAAAAAAAAAAAECAwQFBgf/xAAZAQEBAQEBAQAAAAAAAAAAAAAAAQIDBAX/2gAMAwEAAhADEAAAAegS+XopxRVxZdRaVU1Y2mjE7kcuyqhm'+
  'S8VRlrHS5Kx1LkrHRkcVLdRVXUVFuaRuXY0KwQtZWOo1iMWTFvOPFkw9MY8OXFvGPHkjecc2tSRsPWeV9bw9G3jy15vUuD09TO9TJ2PMmn0Oj1LeBvYNHfHo'+
  'avQjj6uZtddd/NhMj6cMMZ0ziWeUxu0b3nenn4ezV5vUpelh2ePy6YtfjLeu5zs216fFx8+l2Mbw+k2sfLfhO/3PLN3xO3xPX4Zml380jBUVmu5vO7ubxq7i'+
  'sayVFY3bh5tuHLYnK2mMHSG7JVolUrIKRKtEqglUolUliblZjJERGSTHNyQqlYm4EnMU8dc++R47Ml4shkvHcXUVZTksYi5ZIlvGzJWNmW8VRmrFa5Kx1Llr'+
  'HcXU0t1NFVLRiLGhaySRrBBj3hY3j6ZnFWPeIxZMepEXNkK1ZLpi9Z5b0HD09pnmPH79rbzcde55UvfB4fT7Gs+Sv1erZx+t53Jjv6eci6+fEZHrGOdrFLgM'+
  'k6zjVlzjL5cva5PM6PD18v0CXTz83zXv9Ph7fJ36efV4I9Rp6vl9fV4G15a63J5ONrq83b1Pd81Ta6eeW2JlSu5uWqVZ1Tl5t1jedZHjrG7rHWdZHFZtVNFN'+
  'UAykUrJVohWklULCtEqpJVKIm5WFUkTcmObgmLgiaklNS4qxVnrlvDcZsmG1zXiuMtY3WRSJSSuaUllOGmSsVGWsdS5bxXGW8drkuLlu5qLqbGwAFYS41ggj'+
  'phY3j6c1jePphY3j1lQ1UqiWSgTbF0+ds8PV1ubz+j4/d0NHz/cuevs+E9Gelnj9npzlZ53x1tbpK3FaaGXGSzFTrERlNTEZEi1NyV1zNGsYy5uZjNM1sbGJ'+
  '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';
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
