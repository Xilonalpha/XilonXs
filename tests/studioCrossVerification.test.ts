import assert from 'node:assert/strict';
import { runStudioOperation } from '../src/core/studioBridge';

let seed = 123456789;
function next(n:number) {
  seed = (Math.imul(seed,1664525)+1013904223) >>> 0;
  return seed % n;
}
for(let i=0;i<100;i++){
  const terms = Array.from({length:1+next(16)},()=>[next(128),i%2===0?next(17):next(33)-16]);
  const exact = terms.reduce((a,[e,c])=>a+(BigInt(c)<<BigInt(e)),0n);
  const expected = {sign:exact>0n?1:exact<0n?-1:0,weight:terms.every(t=>t[1]>=0)?exact.toString(2).replace(/0/g,'').length:null};
  const reply=runStudioOperation({operation:'sparse',problem:{terms}});
  if(reply.status!=='COMPLETED') throw new Error(reply.reason);
  assert.deepEqual(JSON.parse(reply.result),expected,JSON.stringify(terms));
}
console.log('[PASS] 100 deterministic Python/BigInt differential cases');
