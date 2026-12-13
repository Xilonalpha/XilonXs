import assert from 'node:assert/strict';
import {mkdtempSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {advanceWidthCampaign} from '../src/core/adaptiveWidthCampaign';
import {UnifiedRunRegistry} from '../src/core/unifiedRunRegistry';
const root=mkdtempSync(join(tmpdir(),'xilon-width-'));
try{
 const registry=new UnifiedRunRegistry(root);
 const first=advanceWidthCampaign(null,registry);
 assert.equal(first.rows.length,6);
 assert.equal(first.round,0);
 assert.equal(first.rows[0].exactWidth,2);
 assert.equal(registry.read(first.checkpointId!).engine,'RESEARCH_CAMPAIGN');
 const resumed=advanceWidthCampaign(first.checkpointId,new UnifiedRunRegistry(root));
 assert.equal(resumed.rows.length,6);
 assert.equal(resumed.round,first.pending===0?0:1);
 for(const old of first.rows){
  const next=resumed.rows.find(r=>r.name===old.name)!;
  assert.ok(next.lower>=old.lower);
  if(old.upper!==null)assert.ok(next.upper!==null&&next.upper<=old.upper);
  if(old.exactWidth!==null)assert.deepEqual(next,old);
 }
 assert.throws(()=>advanceWidthCampaign('0'.repeat(64),registry));
 console.log(JSON.stringify({first:first.checkpointId,resumed:resumed.checkpointId,pending:resumed.pending}));
}finally{rmSync(root,{recursive:true,force:true});}
