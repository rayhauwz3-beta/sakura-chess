'use strict';
const assert=require('assert');
const {server,_test}=require('../server');
async function main(){
  await new Promise(r=>server.listen(0,'127.0.0.1',r));
  const base='http://127.0.0.1:'+server.address().port;
  const post=async(p,b)=>{const r=await fetch(base+p,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(b)});const j=await r.json();return{r,j};};
  const state=async(t)=>{const r=await fetch(base+'/api/state?token='+t);return r.json();};
  try{
    let r=await fetch(base+'/healthz');assert.equal(r.status,200);assert.equal((await r.json()).ok,true);
    r=await fetch(base+'/');assert.equal(r.status,200);assert.match(await r.text(),/櫻花棋下/);
    // social share preview: Threads needs OG/Twitter meta + a public cover image
    const homeHtml=await (await fetch(base+'/')).text();
    assert.match(homeHtml,/property="og:title" content="櫻花棋下"/);
    assert.match(homeHtml,/property="og:description"/);
    assert.match(homeHtml,/property="og:type" content="website"/);
    assert.match(homeHtml,/property="og:url" content="https:\/\/sakura-chess-production\.up\.railway\.app\/"/);
    assert.match(homeHtml,/property="og:image" content="https:\/\/sakura-chess-production\.up\.railway\.app\/og-cover\.jpg\?v=20261214-6"/);
    assert.match(homeHtml,/name="twitter:card" content="summary_large_image"/);
    assert.match(homeHtml,/name="twitter:image" content="https:\/\/sakura-chess-production\.up\.railway\.app\/og-cover\.jpg\?v=20261214-6"/);
    r=await fetch(base+'/og-cover.jpg');assert.equal(r.status,200);
    assert.match(r.headers.get('content-type')||'',/^image\/jpeg/);
    assert.match(r.headers.get('cache-control')||'',/public, max-age=86400/);
    assert(r.headers.get('etag'),'og cover has etag');
    const ogBuf=Buffer.from(await r.arrayBuffer());
    assert(ogBuf.length>10000,'og cover is a real image: '+ogBuf.length);
    assert.equal(ogBuf[0],0xff);assert.equal(ogBuf[1],0xd8,'jpeg magic bytes');
    assert.equal(Number(r.headers.get('content-length')),ogBuf.length);
    const ogHead=await fetch(base+'/og-cover.jpg',{method:'HEAD'});assert.equal(ogHead.status,200);
    assert.match(ogHead.headers.get('content-type')||'',/^image\/jpeg/);
    // join vs computer as blue, pink computer moves first
    let a=await post('/api/join',{side:'blue',mode:'computer'});assert.equal(a.j.ok,true);
    let s=await state(a.j.token);assert.equal(s.me.role,'blue');assert.equal(s.seats.pink.type,'computer');assert.equal(s.board.length,81);
    assert.equal([...s.board].filter(c=>c==='P').length,15);assert.equal([...s.board].filter(c=>c==='B').length,15);
    await new Promise(res=>setTimeout(res,900));s=await state(a.j.token);assert.equal(s.turn,'blue','computer moved');
    // move path broadcast: opponent/spectator clients replay the same animation
    assert(s.moveEvent,'computer move broadcast as moveEvent');
    assert.equal(s.moveEvent.color,'pink');assert(s.moveEvent.path.length>=2,'full path broadcast');
    assert.deepEqual(s.lastMove,s.moveEvent.path,'lastMove kept for compatibility');
    assert(['step','jump'].includes(s.moveEvent.kind));assert(s.moveEvent.seq>=1);
    assert(s.moveEvent.durationMs>=120&&s.moveEvent.durationMs<=1500,'animation duration moderate');
    assert.equal(s.moveEvent.board.length,81,'event carries board-after-move for queued replay');
    assert.equal(s.moveEvents[s.moveEvents.length-1].seq,s.moveEvent.seq,'recent moveEvents include latest');
    const cpuSeq=s.moveEvent.seq;
    // legal move via server legal paths
    const paths=_test.legalPaths('blue');assert(paths.length>0);
    let mv=await post('/api/move',{token:a.j.token,path:paths[0]});assert.equal(mv.j.ok,true,JSON.stringify(mv.j));
    s=await state(a.j.token);assert.equal(s.moveEvent.color,'blue','own move broadcast too');
    assert.deepEqual(s.moveEvent.path,paths[0],'own full path broadcast');assert(s.moveEvent.seq>cpuSeq,'move seq monotonic');
    // chat latest 1 line + voice upload
    await post('/api/chat',{token:a.j.token,text:'你好🌸'});
    s=await state(a.j.token);assert.equal(s.chat.length,1);assert.equal(s.chat[0].name,'粉藍棋士');
    const fakeAudio=Buffer.alloc(600,7).toString('base64');
    let v=await post('/api/voice',{token:a.j.token,mime:'audio/webm',data:fakeAudio});assert.equal(v.j.ok,true);
    // human replaces computer instantly
    let b=await post('/api/join',{side:'pink',mode:'computer'});s=await state(b.j.token);
    assert.equal(s.me.role,'pink');assert.equal(s.seats.pink.type,'human');assert.equal(s.seats.blue.type,'human');
    // spectator queues during human-human
    let c=await post('/api/join',{side:'pink',mode:'spectate'});s=await state(c.j.token);
    assert.equal(s.me.role,'spectator');assert.equal(s.me.queue,1);
    // jump validation unit: set up a jump
    _test.reset();const p1=_test.join({side:'pink',mode:'computer'});
    const bd={};bd['4,4']='pink';bd['4,5']='blue';_test.setBoard(bd);
    assert.equal(_test.validPath('pink',['4,4','4,6']),true,'jump over marble');
    assert.equal(_test.validPath('pink',['4,4','4,5']),false,'cannot land on marble');
    // chain jump broadcasts every landing so clients hop segment by segment
    _test.setPhase('battle');_test.applyMove('pink',['4,4','4,6']);
    let ev=_test.snapshot(p1).moveEvent;assert.equal(ev.kind,'jump');assert.deepEqual(ev.path,['4,4','4,6']);
    const bdJ={};bdJ['4,0']='pink';bdJ['4,1']='blue';bdJ['4,3']='blue';_test.setBoard(bdJ);_test.setPhase('battle');
    _test.applyMove('pink',['4,0','4,2','4,4']);
    ev=_test.snapshot(p1).moveEvent;assert.equal(ev.kind,'jump');assert.deepEqual(ev.path,['4,0','4,2','4,4'],'chain path has every landing');
    assert.equal(ev.durationMs,640,'two hops at 320ms each');assert(ev.seq>cpuSeq,'seq keeps increasing across games');
    // anti-blocking: pink target camp full with 14 pink + 1 blue
    const bd2={};for(let i=0;i<9;i++)for(let j=0;j<9;j++){if(i+j>11)bd2[i+','+j]='pink';}
    bd2['8,8']='blue';bd2['0,0']='blue';_test.setBoard(bd2);_test.setPhase('battle');_test.tick();
    let gs=_test.getState();assert.equal(gs.phase,'report');assert.equal(gs.winner,'pink','anti-blocking win');
    // logout clears chat and resets when last human leaves
    _test.reset();const p2=_test.join({side:'pink',mode:'computer'});
    s=await state(p2.token);assert.equal(s.moveEvent,null,'new game: no stale move animation');assert.equal(s.moveEvents.length,0);
    await post('/api/chat',{token:p2.token,text:'清空測試'});
    let lo=await post('/api/leave',{token:p2.token});assert.equal(lo.j.ok,true);
    gs=_test.getState();assert.equal(gs.chat.length,0);assert.equal(gs.phase,'lobby');
    
    // --- regression: voice delivered once, no sender echo, other player hears once
    _test.reset();
    const va=await post('/api/join',{side:'pink',mode:'computer',clientId:'voice-a-123456'});
    const vb=await post('/api/join',{side:'blue',mode:'computer',clientId:'voice-b-123456'});
    await post('/api/voice',{token:va.j.token,mime:'audio/webm',data:fakeAudio});
    s=await state(va.j.token);assert.equal(s.voices.length,0,'sender must not hear own voice echo');
    s=await state(vb.j.token);assert.equal(s.voices.length,1,'other player hears voice');
    await fetch(base+'/api/ping?token='+vb.j.token+'&voiceAck='+s.voices[0].seq);s=await state(vb.j.token);assert.equal(s.voices.length,0,'voice must not repeat after ack');
    // --- regression: refresh/reconnect with same clientId resumes seat, no duplicate
    _test.reset();
    const r1=await post('/api/join',{side:'pink',mode:'computer',clientId:'refresh-123456'});
    const r2=await post('/api/join',{side:'pink',mode:'computer',clientId:'refresh-123456'});
    assert.equal(r2.j.token,r1.j.token,'same client resumes same session');
    s=await state(r2.j.token);assert.equal(s.me.role,'pink');assert.equal(_test.getState().players.size,1);
    let ping=await fetch(base+'/api/ping?token='+r1.j.token);assert.equal(ping.status,200);
    // --- regression: stale disconnected waiting holder cleaned, does not block new player
    _test.reset();
    const w1=await post('/api/join',{side:'pink',mode:'wait',clientId:'stale-wait-123'});
    const holder=_test.getState().players.get(w1.j.token);holder.disconnectedAt=Date.now()-21000;holder.lastSeen=Date.now()-21000;
    _test.cleanup();assert.equal(_test.getState().players.size,0,'stale disconnected player removed');
    assert.equal(_test.getState().phase,'lobby');assert.equal(_test.getState().seats.pink.type,'empty');
    const w2=await post('/api/join',{side:'pink',mode:'computer',clientId:'fresh-player-12'});
    s=await state(w2.j.token);assert.equal(s.me.role,'pink','new player not blocked by stale');
    // --- regression: leave vs computer with spectator remaining clears computer seat
    const sp=await post('/api/join',{side:'blue',mode:'spectate',clientId:'spectator-12345'});
    await post('/api/leave',{token:w2.j.token});
    gs=_test.getState();assert.equal(gs.phase,'lobby');
    assert.equal(gs.seats.pink.type,'empty');assert.equal(gs.seats.blue.type,'empty','no lingering computer seat in lobby');
    // --- end flow: join during report queues as spectator, does not start battle
    _test.reset();
    const g1=await post('/api/join',{side:'pink',mode:'computer',clientId:'report-a-123456'});
    await post('/api/resign',{token:g1.j.token});
    const g2=await post('/api/join',{side:'blue',mode:'computer',clientId:'report-b-123456'});
    s=await state(g2.j.token);assert.equal(s.phase,'report');assert.equal(s.me.role,'spectator');assert.equal(s.me.queue,1);
    assert.equal(s.phaseEndsAt,0,'report has no time limit');
    // staying after the game: text + voice chat still work, nothing auto-restarts
    await post('/api/chat',{token:g1.j.token,text:'完局留低傾偈🌸'});
    s=await state(g2.j.token);assert.equal(s.chat.length,1);assert.equal(s.chat[0].text,'完局留低傾偈🌸');
    let rv=await post('/api/voice',{token:g1.j.token,mime:'audio/webm',data:fakeAudio});assert.equal(rv.j.ok,true,'voice chat after game ends');
    s=await state(g2.j.token);assert.equal(s.voices.length,1,'queued spectator hears post-game voice');
    for(let i=0;i<5;i++)_test.tick();
    await new Promise(res=>setTimeout(res,400));
    s=await state(g1.j.token);assert.equal(s.phase,'report','both staying: no auto restart / no vote timeout');
    assert.equal(s.winner,'blue');
    // seated player leaves after game -> immediate restart, queued spectator fills first, chat reset
    const gNo=s.gameNo;
    await post('/api/leave',{token:g1.j.token});
    let gone=await fetch(base+'/api/state?token='+g1.j.token);assert.equal(gone.status,401,'leaver session ends (back to login)');
    s=await state(g2.j.token);assert.equal(s.phase,'battle','one side leaving restarts immediately');
    assert.equal(s.me.role,'blue','queued spectator priority fills a seat');
    assert.equal(s.seats.pink.type,'computer','no remaining human: computer fills other side');
    assert(s.gameNo>gNo,'new game number');assert.equal(s.chat.length,0,'chat cleared blank on restart');
    assert.equal([...s.board].filter(c=>c==='P').length,15);assert.equal([...s.board].filter(c=>c==='B').length,15,'board reset');
    // --- two humans: both may stay and chat with no time limit; one leaving restarts for the other
    _test.reset();
    const h1=await post('/api/join',{side:'pink',mode:'wait',clientId:'wait-human-1234'});
    s=await state(h1.j.token);assert.equal(s.phase,'waiting');assert.equal(s.seats.blue.type,'empty','wait mode has no computer seat');
    const h2=await post('/api/join',{side:'blue',mode:'wait',clientId:'wait-human-5678'});
    s=await state(h2.j.token);assert.equal(s.phase,'battle');assert.equal(s.me.role,'blue');
    const h3=await post('/api/join',{side:'pink',mode:'spectate',clientId:'queue-spec-1234'});
    await post('/api/resign',{token:h1.j.token});
    s=await state(h2.j.token);assert.equal(s.phase,'report');assert.equal(s.winner,'blue');assert.equal(s.phaseEndsAt,0);
    assert.equal(s.seats.pink.stay,false);assert.equal(s.seats.blue.stay,false,'no stay choice yet: Showa music');
    await post('/api/vote',{token:h2.j.token,choice:'stay'});
    s=await state(h1.j.token);assert.equal(s.seats.blue.stay,true);assert.equal(s.seats.pink.stay,false,'one stay choice only: still Showa music');
    await post('/api/chat',{token:h1.j.token,text:'輸咗都傾陣先'});
    s=await state(h2.j.token);assert.equal(s.chat[0].text,'輸咗都傾陣先','loser can stay and chat');
    assert.equal(s.seats.pink.stay,true);assert.equal(s.seats.blue.stay,true,'both chose to stay/chat: romantic music state');
    for(let i=0;i<5;i++)_test.tick();
    await new Promise(res=>setTimeout(res,400));
    s=await state(h1.j.token);assert.equal(s.phase,'report','two humans staying: never auto-restarts');
    const hNo=s.gameNo;
    await post('/api/leave',{token:h1.j.token});
    gone=await fetch(base+'/api/state?token='+h1.j.token);assert.equal(gone.status,401,'leaver back to login initial state');
    s=await state(h2.j.token);assert.equal(s.phase,'battle','remaining player immediately in new game');
    assert.equal(s.me.role,'blue','remaining player keeps their side');
    assert.equal(s.seats.pink.type,'human','queued spectator fills before computer');
    assert(s.gameNo>hNo);assert.equal(s.chat.length,0,'remaining player chat reset blank, not stuck');
    assert.equal(s.seats.blue.stay,false,'new game clears stay choice: back to Showa music');
    s=await state(h3.j.token);assert.equal(s.me.role,'pink','queued spectator gets the freed side');
    assert.equal(s.chat.length,0);
    // --- two humans, no queue: one leaves after game -> remaining keeps side vs computer
    _test.reset();
    const k1=await post('/api/join',{side:'pink',mode:'wait',clientId:'noqueue-a-12345'});
    const k2=await post('/api/join',{side:'blue',mode:'wait',clientId:'noqueue-b-12345'});
    await post('/api/resign',{token:k2.j.token});
    s=await state(k1.j.token);assert.equal(s.phase,'report');assert.equal(s.winner,'pink');
    await post('/api/leave',{token:k2.j.token});
    s=await state(k1.j.token);assert.equal(s.phase,'battle');assert.equal(s.me.role,'pink','remaining keeps pink');
    assert.equal(s.seats.blue.type,'computer','computer fills when no queued spectator');
    assert.equal([...s.board].filter(c=>c==='P').length,15,'board reset for new game');
    // --- spectator leaving during report does not restart the stay
    _test.reset();
    const m1=await post('/api/join',{side:'pink',mode:'wait',clientId:'specstay-a-1234'});
    const m2=await post('/api/join',{side:'blue',mode:'wait',clientId:'specstay-b-1234'});
    const m3=await post('/api/join',{side:'pink',mode:'spectate',clientId:'specstay-c-1234'});
    await post('/api/resign',{token:m1.j.token});
    await post('/api/leave',{token:m3.j.token});
    s=await state(m2.j.token);assert.equal(s.phase,'report','spectator leaving does not end post-game stay');
    await post('/api/leave',{token:m1.j.token});
    s=await state(m2.j.token);assert.equal(s.phase,'battle');assert.equal(s.seats.pink.type,'computer');
    // --- client regression markers: session resume, ping, sticky chat, no mojibake
    const html=await (await fetch(base+'/')).text();
    assert.match(html,/sakuraToken/);assert.match(html,/\/api\/ping/);assert.match(html,/position:sticky/);
    assert.match(html,/留低聊天/);assert.match(html,/冇時限/);assert.equal(html.includes('完局報告5秒'),false,'no 5s report pressure');assert.equal(html.includes('是否繼續新局'),false,'no continue vote');
    assert.equal(html.includes('\uFFFD'),false,'no mojibake in client');
    // --- client music: romantic only for two humans staying after game, Showa otherwise
    assert.match(html,/function bothHumansStayingChat\(\)/);
    assert.match(html,/state\.phase==='report'&&state\.seats&&state\.seats\.pink&&state\.seats\.blue&&state\.seats\.pink\.type==='human'&&state\.seats\.blue\.type==='human'&&state\.seats\.pink\.stay&&state\.seats\.blue\.stay/,'romantic music requires report phase, both seats human, both chose to stay');
    assert.match(html,/function desiredMusicMode\(\)\{return bothHumansStayingChat\(\)\?'romantic':'showa';\}/,'leave/new game returns to Showa music');
    assert.match(html,/romantic:\{interval:1180/,'romantic mode is a slower tempo than Showa');
    assert.match(html,/chordVol:\.021,melDur:1\.9,melVol:\.027/,'romantic music stays low under voice chat');
    assert.match(html,/function syncMusicMode\(\)/);assert.match(html,/syncMusicMode\(\);\}/,'render/reset sync music mode with game state');
    assert.match(html,/duckMusic\(true\)/);assert.match(html,/duckMusic\(false\)/,'music ducks while voice plays');
    assert.match(html,/if\(musicOn\)unlockAudio\(\);else stopMusic\(\);/,'music icon toggle still controls playback');
    // --- client move animation: glide steps, hop chain jumps, route + landing rings
    assert.match(html,/requestAnimationFrame/,'animation driven by rAF');
    assert.match(html,/animQueue/);assert.match(html,/s\.moveEvents/,'client consumes broadcast move paths');
    assert.match(html,/lastMoveSeq===null/,'first sight/refresh baselines seq, never replays old move');
    assert.match(html,/routeLine/);assert.match(html,/routeDone/);assert.match(html,/landRing/,'route trajectory and landing rings drawn');
    assert.match(html,/Math\.sin\(Math\.PI\*t\)\*27/,'jump hops rise and fall');
    assert.match(html,/13\*\(1-\.45\*air\)/,'shadow shrinks while airborne');
    assert.match(html,/hideDest/,'moving marble hidden at destination while animating');
    assert.match(html,/function pick\(k\)\{if\(anim\|\|animQueue\.length\|\|busy/,'no picking during animation');
    assert.match(html,/async function move\(path\)\{if\(busy\|\|anim\|\|animQueue\.length/,'no double-tap move during animation');
    assert.match(html,/function resetToLogin\(msg\)\{[^}]*cancelAnim\(\)/,'logout leaves no animation residue');
    assert.match(html,/cancelAnim\(\);lastMoveSeq=s\.moveEvent/,'new game cancels old animation');
    assert.match(html,/棋子移動中/,'status shows move in progress');
    // --- login cover: embedded, normal proportions, title never cropped
    assert.match(html,/id="cover" class="cover" src="data:image\/webp;base64,/,'cover embedded as compressed webp');
    assert.match(html,/\.cover\{[^}]*aspect-ratio:1\/2;object-fit:contain/,'cover keeps 1:2 ratio, no stretch/crop');
    assert.match(html,/每邊15粒三角形營地/,'cover alt notes 15-marble triangle camps');
    assert(html.indexOf('id="cover"')<html.indexOf('選擇你嘅一方'),'login controls below the cover');
    assert(!html.includes('固定暱稱：粉紅棋士／粉藍棋士／觀戰者'),'login nickname note removed');
    assert(!html.includes('棋盤自動轉動你嗰方喺下方'),'login explanation removed, layout tightened');
    assert(html.length<210000,'homepage stays light with embedded cover: '+html.length);
    assert.match(html,/lastBoardSig/,'clock/chat refreshes skip rebuilding board SVG');
    assert.match(html,/<div id="chat"><\/div>/,'chat starts blank');
    assert(!html.includes('\u5982\u6709\u5929\u6afb\u82b1\u518d\u958b'),'removed phrase absent from client');
    assert.match(html,/#chat\{[^}]*height:42px[^}]*min-height:42px[^}]*max-height:42px/,'chat fixed one-line height');
    const serverSrc=require('fs').readFileSync(require('path').join(__dirname,'..','server.js'),'utf8');
    assert.match(serverSrc,/cleanup\(\);broadcast\(\);\}catch\(e\)\{\}\},1000\)/,'heartbeat broadcast slowed, actions broadcast immediately');
    assert.match(serverSrc,/settleChecked/,'no-move scan cached per move');
    assert.match(html,/animQueue\.length>=2\)d\*=.55/,'queued moves speed up, game not dragged');

    console.log('SMOKE TEST PASSED');
  }finally{server.close();setTimeout(()=>process.exit(0),100);}
}
main().catch(e=>{console.error(e);process.exit(1);});
