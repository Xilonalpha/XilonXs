import fs from 'node:fs';
import {verifyResolutionTrace} from './resolutionTraceVerifier.mts';
import {deriveEpistemicStatus} from './epistemicStatus.mts';
const req=JSON.parse(fs.readFileSync(0,'utf8'));
if (req.op==='status') console.log(JSON.stringify({status:deriveEpistemicStatus(req.evidence)}));
else {
 const accepted=verifyResolutionTrace(req.input,req.trace,req.width);
 console.log(JSON.stringify({accepted,status:accepted?deriveEpistemicStatus({internalVerifierExecuted:true,internalVerifierPassed:true}):"REJECTED"}));
}
