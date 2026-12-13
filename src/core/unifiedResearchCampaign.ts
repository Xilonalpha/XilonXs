import { orchestrateAndRecord, type UnifiedProblem } from './unifiedOrchestrator';
import { UnifiedRunRegistry } from './unifiedRunRegistry';

export function runUnifiedResearchCampaign(problems: readonly UnifiedProblem[], maxRuns: number, registry = new UnifiedRunRegistry()) {
  if(!Array.isArray(problems)||problems.length>1000||!Number.isSafeInteger(maxRuns)||maxRuns<1||maxRuns>10)throw new Error('Invalid campaign budget');
  const records: Array<{index:number;runId:string|null;status:'RECORDED'|'UNRESOLVED';reason?:string}>=[];
  for(let i=0;i<Math.min(maxRuns,problems.length);i++){
    try {
      const {runId}=orchestrateAndRecord(problems[i],registry);
      records.push({index:i,runId,status:runId?'RECORDED':'UNRESOLVED'});
    } catch(e) {
      records.push({index:i,runId:null,status:'UNRESOLVED',reason:e instanceof Error?e.message:String(e)});
    }
  }
  return {schema:'xilon.campaign/v1',provenance:'SUPPLIED_PROBLEMS',novelty:'NOT_ASSESSED',literature:'NOT_CHECKED_BY_CAMPAIGN',records,pending:problems.length-records.length};
}
