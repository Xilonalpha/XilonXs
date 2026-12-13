import assert from 'node:assert/strict';
import { mkdtempSync, rmSync, appendFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { advanceResearchCampaign } from '../src/core/persistentResearchCampaign';
import { UnifiedRunRegistry } from '../src/core/unifiedRunRegistry';
import type { UnifiedProblem } from '../src/core/unifiedOrchestrator';
const dir=mkdtempSync(join(tmpdir(),'xilon-campaign-'));
try{
 const registry=new UnifiedRunRegistry(dir);
 const problems:UnifiedProblem[]=[1,2,3].map(n=>({kind:'STUDIO',request:{operation:'sparse',problem:{terms:[[n,1]]}}}));
 const first=advanceResearchCampaign(problems,1,null,registry);
 assert.equal(first.next,1);assert.equal(first.pending,2);
 const second=advanceResearchCampaign(problems,2,first.checkpointId,new UnifiedRunRegistry(dir));
 assert.equal(second.next,3);assert.equal(second.pending,0);
 assert.deepEqual(second.records.slice(0,1),first.records);
 for(const r of second.records){assert.equal(r.status,'RECORDED');assert.ok(r.runId);assert.equal(registry.read(r.runId!).engine,'STUDIO_PRODUCTION');}
 assert.throws(()=>advanceResearchCampaign(problems.slice().reverse(),1,first.checkpointId,registry));
 assert.equal(advanceResearchCampaign(problems,1,second.checkpointId,registry).checkpointId,second.checkpointId);
 appendFileSync(join(dir,first.checkpointId+'.json'),' ');
 assert.throws(()=>advanceResearchCampaign(problems,1,first.checkpointId,registry));
}finally{rmSync(dir,{recursive:true,force:true});}
console.log('[PASS] campaign resume and integrity');
