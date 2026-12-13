import assert from 'node:assert/strict';
import { readFileSync, mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { orchestrateAndRecord, orchestrateUnifiedProblem } from '../src/core/unifiedOrchestrator';
import { UnifiedRunRegistry } from '../src/core/unifiedRunRegistry';
const base='studio_import/rewind/xilonai_mvp/examples/';
const problem=JSON.parse(readFileSync(base+'rewind.json','utf8'));
const dir=mkdtempSync(join(tmpdir(),'xilon-rewind-'));
try {
  const registry=new UnifiedRunRegistry(dir);
  const {result,runId}=orchestrateAndRecord({kind:'REWIND',mode:'rewind',request:problem},registry);
  if(result.engine!=='STUDIO_REWIND'||result.result.status!=='COMPLETED'||!runId)throw new Error(JSON.stringify(result));
  const receipt=JSON.parse(result.result.result);
  assert.equal(receipt.status,'CERTIFIED_MINIMUM');
  assert.equal(receipt.evidence.effects,4);
  assert.equal(receipt.evidence.minimum_tests,2);
  assert.equal(registry.read(runId).engine,'STUDIO_REWIND');
  const replay=JSON.parse(readFileSync(base+'rewind-replay.json','utf8'));
  const check=(request:unknown)=>orchestrateUnifiedProblem({kind:'REWIND',mode:'rewind-replay',request});
  const valid=check(replay);
  if(valid.engine!=='STUDIO_REWIND'||valid.result.status!=='COMPLETED')throw new Error(JSON.stringify(valid));
  assert.equal(JSON.parse(valid.result.result).status,'CERTIFIED_MINIMUM');
  replay.certificate.directions.before_to_after.selected=[];
  const invalid=check(replay);
  assert.equal(invalid.engine,'STUDIO_REWIND');
  if(invalid.engine==='STUDIO_REWIND')assert.equal(invalid.result.status,'UNKNOWN');
}finally{rmSync(dir,{recursive:true,force:true});}
console.log('[PASS] Rewind generation, original replay, tamper rejection and registry');
