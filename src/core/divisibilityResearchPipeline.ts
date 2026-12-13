import { searchDivisibilityHypotheses } from './divisibilityHypothesisSearch';
import { certifyPowerDivisibility, verifyPowerDivisibility } from './divisibilityCertificate';
export function runDivisibilityResearch(trainEnd=16,testEnd=128){
 return searchDivisibilityHypotheses(trainEnd,testEnd).map(h=>{
  const certificate=h.counterexample?null:certifyPowerDivisibility(h.exponent,h.divisor);
  const verified=certificate!==null&&verifyPowerDivisibility(certificate);
  return {...h,certificate,universalProof:verified,proofStatus:verified?'EXACT_CERTIFICATE_REPLAYED':h.counterexample?'REFUTED':'UNRESOLVED',novelty:'NOT_ASSESSED',leanVerified:false};
 });
}
