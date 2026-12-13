import assert from 'node:assert/strict';
import { refineBinaryHypotheses } from '../src/core/binaryHypothesisRefinement';
const rows=refineBinaryHypotheses();
assert.equal(rows.length,28);
for(const row of rows){
  assert.ok(row.revised.numerator>=row.original.numerator);
  assert.deepEqual(row.originalCounterexamplePreserved,row.original.counterexample);
  assert.equal(row.universalProof,false);
  for(const h of [row.original,row.revised]){
    const weight=(n:number)=> (BigInt(h.base)**BigInt(n)).toString(2).split('1').length-1;
    const bound=(n:number)=>1+Math.floor(n*h.numerator/h.denominator);
    for(let n=1;n<=h.trainingDomain[1];n++)assert.ok(weight(n)<=bound(n));
    let first=null;
    for(let n=h.testDomain[0];n<=h.testDomain[1];n++){
      if(weight(n)>bound(n)){first={n,weight:weight(n),bound:bound(n)};break;}
    }
    assert.deepEqual(h.counterexample,first);
    assert.equal(h.status,first?'REFUTED':'HOLDS_ON_FINITE_DOMAIN');
  }
}
assert.throws(()=>refineBinaryHypotheses(32,256,256));
console.log('[PASS] 28 binary hypothesis refinement records');
