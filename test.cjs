const assert=require('node:assert/strict'),{move,shortest}=require('./machine.js');
for(let n=2;n<=12;n++){
  const s=(1<<n)-1, word=shortest(n,s);
  assert.equal(word.length,(n-1)**2);
  for (let u=1;u<=s;u++) for(const a of 'AB'){
    let v=0;
    for(let j=0;j<n;j++)if(u&(1<<j))v|=1<<(a==='A'?(j+1)%n:j===n-1?0:j);
    assert.equal(move(n,u,a),v);
  }
  const ends=Array.from({length:n},(_,i)=>[...word].reduce((j,a)=>a==='A'?(j+1)%n:j===n-1?0:j,i));
  assert.equal(new Set(ends).size,1);
  console.log(n,word.length,'OK');
}
