import assert from 'node:assert/strict';
import { verifyIntegerCertificate as verify } from '../src/core/integerCertificateVerifier';
import { runStudioOperation } from '../src/core/studioBridge';

for(let k=1;k<=12;k++){
  const problem={matrix:[[2],[-2]],rhs:[2*k-1,-2*k+1],dimension:1};
  const reply=runStudioOperation({operation:'exact-certificate',problem});
  if(reply.status!=='COMPLETED')throw new Error(reply.reason);
  const r=JSON.parse(reply.result);
  assert.equal(r.status,'CERTIFIED_INFEASIBLE');
  assert.equal(verify(problem.matrix,problem.rhs,1,r.certificate),true);
  assert.equal(verify(problem.matrix,problem.rhs,1,[]),false);
  assert.equal(verify(problem.matrix,problem.rhs,1,[...r.certificate,['add',0,1,-1,1]]),false);
  assert.equal(verify(problem.matrix,problem.rhs,1,[['floor',999999]]),false);
}
assert.equal(verify([[2],[-2]],[2,-2],1,[['floor',0],['floor',1],['add',2,3,1,1]]),false);
console.log('[PASS] Independent integer certificate replay and adversarial cases');
