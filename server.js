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
    if(url.pathname==='/'||url.pathname==='/index.html')return serveStatic(req,res,'index.html');
    return sendJson(req,res,404,{ok:false,error:'not_found'});
  }catch(e){console.error(e);if(!res.headersSent)sendJson(req,res,e.status||400,{ok:false,error:'bad_request'});}
}
const server=http.createServer(handle);server.headersTimeout=10000;server.requestTimeout=15000;server.keepAliveTimeout=5000;
if(require.main===module)server.listen(PORT,HOST,()=>console.log(`櫻花棋下 listening on http://${HOST}:${PORT}`));
module.exports={server,_test:{join,snapshot,legalPaths,validPath,applyMove,setBoard:b=>{board={...b};},getState:()=>({phase,winner,board,seats,players,chat}),reset:()=>{players.clear();chat=[];voices=[];seats={pink:{type:'empty',token:null},blue:{type:'empty',token:null}};phase='lobby';gameNo=0;resetBoard();},setPhase:p=>phase=p,tick,cleanup,nextGame,removePlayer}};
