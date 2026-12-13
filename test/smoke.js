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
    console.log('SMOKE TEST PASSED');
  }finally{server.close();setTimeout(()=>process.exit(0),100);}
}
main().catch(e=>{console.error(e);process.exit(1);});
