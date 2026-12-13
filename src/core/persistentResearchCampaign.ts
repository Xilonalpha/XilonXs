import { createHash } from 'node:crypto';
import { runUnifiedResearchCampaign } from './unifiedResearchCampaign';
import { UnifiedRunRegistry } from './unifiedRunRegistry';
import type { UnifiedProblem } from './unifiedOrchestrator';

type Batch=ReturnType<typeof runUnifiedResearchCampaign>;
type Checkpoint={schema:'xilon.campaign.checkpoint/v1';inputHash:string;next:number;records:Batch['records']};
const hash=(s:string)=>createHash('sha256').update(s).digest('hex');
export function advanceResearchCampaign(problems:readonly UnifiedProblem[],maxRuns:number,previousId:string|null=null,registry=new UnifiedRunRegistry()){
  if(!Array.isArray(problems)||problems.length>1000)throw new Error('Invalid campaign size');
  const raw=JSON.stringify(problems,(_k,v)=>{
    if(typeof v==='number'&&(!Number.isFinite(v)||(Number.isInteger(v)&&!Number.isSafeInteger(v))))throw new Error('Unsafe number');
    return v;
  });
  const inputHash=hash(raw);
  let state:Checkpoint={schema:'xilon.campaign.checkpoint/v1',inputHash,next:0,records:[]};
  if(previousId){
    const stored=registry.read(previousId);
    if(stored.engine!=='RESEARCH_CAMPAIGN'||stored.requestJson!==raw)throw new Error('Checkpoint input mismatch');
    state=JSON.parse(stored.resultJson);
    if(state.schema!=='xilon.campaign.checkpoint/v1'||state.inputHash!==inputHash||!Number.isSafeInteger(state.next)||state.next<0||state.next>problems.length||!Array.isArray(state.records)||state.records.length!==state.next||state.records.some((r,i)=>r.index!==i))throw new Error('Invalid checkpoint');
  }
  const batch=runUnifiedResearchCampaign(problems.slice(state.next),maxRuns,registry);
  const records=[...state.records,...batch.records.map(r=>({...r,index:r.index+state.next}))];
  const next:Checkpoint={...state,next:records.length,records};
  const checkpointId=registry.record('RESEARCH_CAMPAIGN',raw,JSON.stringify(next));
  return {checkpointId,...next,pending:problems.length-next.next,novelty:'NOT_ASSESSED',literature:'NOT_CHECKED'};
}
