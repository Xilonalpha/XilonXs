import {runResolutionWidthResearch} from './resolutionWidthResearch';
import {UnifiedRunRegistry} from './unifiedRunRegistry';
type Row=ReturnType<typeof runResolutionWidthResearch>[number];
type State={schema:'xilon.width.campaign/v1';round:number;previousId:string|null;rows:Row[]};
const request=JSON.stringify({kind:'ADAPTIVE_WIDTH_V1'});
export function advanceWidthCampaign(previousId:string|null=null,registry=new UnifiedRunRegistry()){
 let previous:State|null=null;
 if(previousId){
  const stored=registry.read(previousId);
  if(stored.engine!=='RESEARCH_CAMPAIGN'||stored.requestJson!==request)throw new Error('Wrong campaign');
  previous=JSON.parse(stored.resultJson);
  if(!previous||previous.schema!=='xilon.width.campaign/v1'||!Number.isSafeInteger(previous.round)||previous.round<0||!Array.isArray(previous.rows))throw new Error('Invalid checkpoint');
  if(previous.rows.every(r=>r.exactWidth!==null))return {...previous,checkpointId:previousId,pending:0};
 }
 const round=previous?previous.round+1:0;
 const scale=2**round;
 const names=previous?.rows.filter(r=>r.exactWidth===null).map(r=>r.name);
 const fresh=runResolutionWidthResearch({scale,maxWidth:5+round,names});
 const rows=previous?previous.rows.map(old=>{
  const next=fresh.find(r=>r.name===old.name);
  if(!next)return old;
  const lower=Math.max(old.lower,next.lower);
  const upper=old.upper===null?next.upper:next.upper===null?old.upper:Math.min(old.upper,next.upper);
  if(upper!==null&&lower>upper)throw new Error('Inconsistent cumulative bounds');
  return {...next,lower,upper,exactWidth:upper!==null&&upper===lower?upper:null};
 }):fresh;
 const state:State={schema:'xilon.width.campaign/v1',round,previousId,rows};
 const checkpointId=registry.record('RESEARCH_CAMPAIGN',request,JSON.stringify(state));
 return {...state,checkpointId,pending:rows.filter(r=>r.exactWidth===null).length};
}
