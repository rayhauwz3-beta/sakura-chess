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
    // join vs computer as blue, pink computer moves first
    let a=await post('/api/join',{side:'blue',mode:'computer'});assert.equal(a.j.ok,true);
    let s=await state(a.j.token);assert.equal(s.me.role,'blue');assert.equal(s.seats.pink.type,'computer');assert.equal(s.board.length,81);
    assert.equal([...s.board].filter(c=>c==='P').length,15);assert.equal([...s.board].filter(c=>c==='B').length,15);
    await new Promise(res=>setTimeout(res,900));s=await state(a.j.token);assert.equal(s.turn,'blue','computer moved');
    // legal move via server legal paths
    const paths=_test.legalPaths('blue');assert(paths.length>0);
    let mv=await post('/api/move',{token:a.j.token,path:paths[0]});assert.equal(mv.j.ok,true,JSON.stringify(mv.j));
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
    // anti-blocking: pink target camp full with 14 pink + 1 blue
    const bd2={};for(let i=0;i<9;i++)for(let j=0;j<9;j++){if(i+j>11)bd2[i+','+j]='pink';}
    bd2['8,8']='blue';bd2['0,0']='blue';_test.setBoard(bd2);_test.setPhase('battle');_test.tick();
    let gs=_test.getState();assert.equal(gs.phase,'report');assert.equal(gs.winner,'pink','anti-blocking win');
    // logout clears chat and resets when last human leaves
    _test.reset();const p2=_test.join({side:'pink',mode:'computer'});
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
    // --- regression: join during report queues as spectator, does not start battle
    _test.reset();
    const g1=await post('/api/join',{side:'pink',mode:'computer',clientId:'report-a-123456'});
    await post('/api/resign',{token:g1.j.token});
    const g2=await post('/api/join',{side:'blue',mode:'computer',clientId:'report-b-123456'});
    s=await state(g2.j.token);assert.equal(s.phase,'report');assert.equal(s.me.role,'spectator');assert.equal(s.me.queue,1);
    // --- regression: vote leave frees session (back to login), queued spectator seats vs computer
    _test.setPhase('vote');
    await post('/api/vote',{token:g1.j.token,choice:'leave'});
    let gone=await fetch(base+'/api/state?token='+g1.j.token);assert.equal(gone.status,401,'vote leave ends session');
    s=await state(g2.j.token);assert.equal(s.phase,'battle');assert.equal(s.me.role,'blue','queued spectator priority into new game');
    assert.equal(s.seats.pink.type,'computer');
    // --- regression: wait mode second human starts battle; spectator queue priority on continue
    _test.reset();
    const h1=await post('/api/join',{side:'pink',mode:'wait',clientId:'wait-human-1234'});
    s=await state(h1.j.token);assert.equal(s.phase,'waiting');assert.equal(s.seats.blue.type,'empty','wait mode has no computer seat');
    const h2=await post('/api/join',{side:'blue',mode:'wait',clientId:'wait-human-5678'});
    s=await state(h2.j.token);assert.equal(s.phase,'battle');assert.equal(s.me.role,'blue');
    const h3=await post('/api/join',{side:'pink',mode:'spectate',clientId:'queue-spec-1234'});
    await post('/api/resign',{token:h1.j.token});_test.setPhase('vote');
    await post('/api/vote',{token:h1.j.token,choice:'continue'});
    await post('/api/vote',{token:h2.j.token,choice:'continue'});
    s=await state(h3.j.token);assert.equal(s.phase,'battle');assert.equal(s.me.role,'pink','queued spectator gets preferred side first');
    // --- client regression markers: session resume, ping, sticky chat, no mojibake
    const html=await (await fetch(base+'/')).text();
    assert.match(html,/sakuraToken/);assert.match(html,/\/api\/ping/);assert.match(html,/position:sticky/);
    assert.equal(html.includes('\uFFFD'),false,'no mojibake in client');

    console.log('SMOKE TEST PASSED');
  }finally{server.close();setTimeout(()=>process.exit(0),100);}
}
main().catch(e=>{console.error(e);process.exit(1);});
