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
  clearChatForNewGame(); // consistent with logout clearing: new game starts with a blank chat line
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
  '/9j/4AAQSkZJRgABAQAAAQABAAD/2wBDAAQDAwMDAgQDAwMEBAQFBgoGBgUFBgwICQcKDgwPDg4MDQ0PERYTDxAVEQ0NExoTFRcYGRkZDxIbHRsYHRYYGRj/'+
  '2wBDAQQEBAYFBgsGBgsYEA0QGBgYGBgYGBgYGBgYGBgYGBgYGBgYGBgYGBgYGBgYGBgYGBgYGBgYGBgYGBgYGBgYGBj/wgARCAJ2BLADASIAAhEBAxEB/8QA'+
  'GwAAAwEBAQEBAAAAAAAAAAAAAAECAwQFBgf/xAAZAQEBAQEBAQAAAAAAAAAAAAAAAQIDBAX/2gAMAwEAAhADEAAAAfonD4eu3FF3FF3FpdTVy2nYxFzTkZus'+
  '6rS8rjWsqXasrmtKzqXSs7i6iyqmkpzVUJ3LQrklzvKzrPfOcdMunPLHXDrjPHXHrzyz0z6YiaWsyNqe94fv+X1bZ615PevB9Pk575NPY+Zrj9D0fUXwO7Dh'+
  '6cPQ5fQjh7PM6vXXo8eJo+vnxjdXGS3kzdpO75309/P9Dl831Kl9LHp8fh1y5/GXTXuedt0+v5/kb8XsY6Y/SdWfHfwnv+58q6dfB38Hv+bMWvV4oKIVKs6q'+
  '5vG70jTn00uL560rOufTRw86tw86ty5aaYwaIbqVashWrIVohWJBSWVSWVSiJuZc40giNJXObghVMsTcEqphvN8vVrWVxrpjoa3nZpUUlCLliWs0SWW82mtZ'+
  'VG14WbXjcu1ZXNa1ncul53JdTRVTQxGstJawSR0wZvPpynKsuuIyvLpzjK895zi51M1ZZFOpV7viel5vX6rPmPn/AFOrr28iX2/lS+vneP0/RvHyV/V8qeP6'+
  '3zt8/R9ROi7+XI0esZz1ZS4Gk6xmrNYzL8ua9ryfM9Hy+7zPfS7eXzfmvv8Aj8/0Pk7+oj2fMj6jj5fF7vV8Dq+WuuyfJzdPcxD6fxlNLv5UNwqdSlq86dze'+
  'bdQ8b0edY3o83z3pWdY3o4rOrqaimqAZYiioVqyFaIKCFSJVIhUpYm5WI0hM5uVzjSCIuCJqYmalcqxrn32vG5d9MNDfTDSXWs6SyHYyVrNKS5pw00rKja8d'+
  'Jdrx0jW87zdNM7mtbi4upuHSLGhWEuOnMzefXks3l25LJ59eaycbzMVFkqksluWKpwrWPn9voeb5/o/P+l6HD8/7lx6/T8J9HL9LPj+z24yt56cebm9JGVph'+
  'rmRMVO8RGpvORohcnZMc5tGueZc6kxtMvR0ZLy+zy/Q+U7Mej5c+58/t5/h/vfzr9Lxs8z2vG9vzpGejzqhylFQUNG0VZJm28znvV5Vz6a1lXLpteV43rWdy'+
  '6VFFVNUDLEqKhWohUiZuSZqYUuVUuRRUEzUkRcVOdwTFSTFwcdY1npvpz6S9GnPpL0ac9y71jRqZlaKC5okuacsuopNNM9JdNM9c3S40lvSdM6u50h2qgYIp'+
  'qdZmKjrzjOsu3Kcqy78Vk8+vMgnUSZCbeNpus6mmyfb8bz+Hp2+X9P7Tw+6fT5I6Z83xvrbzvxOn1N+nO+nzMOM9GPnsc36ZfC/VanbK+Z6Y+onh8HF+tMOz'+
  'vjK+D0uWpw5vP569TPTT28MI248XbWeWzXp5I686zp2cnzv1/l8vV5fyX6r089+Jwer5fr8abffyqipVQ0BrWQFqAkUQc96VnXLrpeV8uu15act63leda1nZ'+
  'o4qynLpiATQpcwpcikmVSQOVBUJWEk0Q5JlzUzUkzSPKrK7Nbx0mttMLl3057mt6wpdjJmryotw7LqLS7jSK1jWL0nTNvRaZtazpK9FeaUMFSSZuNZjLXLpz'+
  'zx1x78s8dMu/GIqOmJmlqJlZ0qdc9jp41LoI+Y+p8Pl3+b+89L2vH7PhPpuP3rujWOnmlaqsvz39E/MfD39buzvnrw/t+DXpn1/mfovgeuPrNuDLN945u71c'+
  'fkve+L+t+f6ebDmcv003P2fDPz30PyXi7+30+V63flMaz6eGc6hlXXwY69HTzace/leZ6fnenzDb7eYbeailqJNbwpc6yIQOXnVVFcet6Z3y66aZact63led'+
  'aXlZpWVGjh2U4Y0kOSZVJCkEQQoHMzVTMpczNVKVORCTCRi+JU1041cVLpWdzWlZU1rWTmtXnS6Vla6XncaXGiVrOkVtOsVrOubWi1zXorydq5U24SpERpGs'+
  '55bZdMY4749uWOO+XbljGsdMQrCaqs6Vu+e5qqzqFojLDq+dx3+r9z4/6jj362leVS6jMqa5vlPtPnuHTr+T+187GvF+2+U+p1Ob5L7n5nWX7U/J5v1nR8j9'+
  'j1x8X9J52+NeK/q+KI7eTu9XHH4f7z5znv3VrHq8+U6u3F6RNbfOYTw9Pn/S79+HzeHpcHq8qp104opxBc2RNz0xE3OswqQmPOnSrl0dzXPpdxfPd1FZt1nU'+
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
