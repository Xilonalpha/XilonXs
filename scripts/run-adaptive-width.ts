import {advanceWidthCampaign} from '../src/core/adaptiveWidthCampaign';
import {existsSync,readFileSync,writeFileSync,renameSync,mkdirSync} from 'node:fs';
import {dirname} from 'node:path';
const pointer=process.env.XILON_WIDTH_CHECKPOINT??'research_archive/adaptive-width.latest';
mkdirSync(dirname(pointer),{recursive:true});
let id=existsSync(pointer)?readFileSync(pointer,'utf8').trim():null;
for(;;){
 const result=advanceWidthCampaign(id);
 const temp=pointer+'.'+process.pid+'.tmp';
 writeFileSync(temp,result.checkpointId+'\n',{flag:'wx'});
 renameSync(temp,pointer);
 console.log(JSON.stringify({round:result.round,checkpointId:result.checkpointId,pending:result.pending,rows:result.rows.map(({name,lower,upper,exactWidth})=>({name,lower,upper,exactWidth}))}));
 if(result.pending===0)break;
 id=result.checkpointId;
}
