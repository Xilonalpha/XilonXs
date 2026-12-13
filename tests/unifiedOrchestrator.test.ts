import assert from 'node:assert/strict';
import { orchestrateUnifiedProblem } from '../src/core/unifiedOrchestrator';

const studio = orchestrateUnifiedProblem({kind:'STUDIO',request:{operation:'sparse',problem:{terms:[[0,1],[1000000000,1]]}}});
assert.equal(studio.engine,'STUDIO_PRODUCTION');
if(studio.engine==='STUDIO_PRODUCTION'){
  assert.equal(studio.verification,'NOT_INDEPENDENTLY_ESTABLISHED');
  assert.equal(studio.result.status,'COMPLETED');
  if(studio.result.status==='COMPLETED') assert.deepEqual(JSON.parse(studio.result.result),{sign:1,weight:2});
}
const invalid = orchestrateUnifiedProblem({kind:'STUDIO',request:{operation:'unsupported',problem:{}}});
assert.equal(invalid.engine,'STUDIO_PRODUCTION');
if(invalid.engine==='STUDIO_PRODUCTION') assert.equal(invalid.result.status,'UNKNOWN');
const native = orchestrateUnifiedProblem({kind:'PARAMETRIC_ADDITION_CHAIN',schema:'2^k-1'});
assert.equal(native.engine,'XILONXS');
if(native.engine==='XILONXS') assert.equal(native.result.problemKind,'PARAMETRIC_ADDITION_CHAIN');
console.log('[PASS] Unified orchestrator routing');
