import assert from 'node:assert/strict';
import { runStudioOperation } from '../src/core/studioBridge';

function run(request: unknown) {
  const reply = runStudioOperation(request);
  if (reply.status !== 'COMPLETED') throw new Error(reply.reason);
  return JSON.parse(reply.result);
}
assert.deepEqual(run({operation:'sparse',problem:{terms:[[0,1],[0,1],[1000000000,1]]}}),{sign:1,weight:2});
assert.deepEqual(run({operation:'sparse',problem:{terms:[[0,1],[0,-1]]}}),{sign:0,weight:null});
const problem = {matrix:[[1],[-1]],rhs:[0,-1],dimension:1};
const result = run({operation:'exact-certificate',problem});
assert.equal(result.status,'CERTIFIED_INFEASIBLE');
assert.equal(run({operation:'verify-exact-certificate',problem,certificate:result.certificate}).verified,true);
assert.equal(runStudioOperation({operation:'sparse',problem:{terms:[[0,'invalid']]}}).status,'UNKNOWN');
console.log('[PASS] Original Studio Production integration');
