import { generatePigeonholeCnf,generateTseitinCnf } from '../engine/combinatorialGenerators';
import { exactResolutionWidth } from './exactResolutionWidth';
import { verifyResolutionTrace } from './resolutionTraceVerifier';
import { verifyCompactSaturation } from './compactResolutionVerifier';

import { solvePartialAssignmentGame } from './partialAssignmentGame';
import { verifyPartialAssignmentStrategy } from './partialAssignmentVerifier';

export function runResolutionWidthResearch(){
 const instances=[
  ...[1,2,3].map(n=>({name:'PHP-'+n,cnf:generatePigeonholeCnf(n)})),
  ...(['circulant','ladder','twisted'] as const).map(t=>({name:'Tseitin-6-'+t,cnf:generateTseitinCnf(6,true,t).cnf}))
 ];
 return instances.map(({name,cnf})=>{
  let lower=0,upper:number|null=null;
  const trials=[];
  for(let width=0;width<=5;width++){
   const result=exactResolutionWidth(cnf.clauses,width,3000,100000);
   const refutation=result.trace!==null&&verifyResolutionTrace(cnf.clauses,result.trace,width);
   const saturation=result.saturationCertificate!==null&&verifyCompactSaturation(cnf.clauses,result.saturationCertificate,width,100000).verified;
   const game=solvePartialAssignmentGame(cnf.clauses,cnf.numVars,width,20000,2000000);
   const gameVerified=game.status==='LOWER_BOUND'&&verifyPartialAssignmentStrategy(cnf.clauses,cnf.numVars,width,game.certificate);
   if(refutation&&(saturation||gameVerified))throw new Error('Contradictory verified certificates: '+name);
   if(refutation)upper=width;
   if(saturation||gameVerified)lower=Math.max(lower,width+1);
   trials.push({width,result,refutation,saturation,game,gameVerified});
   if(refutation)break;
  }
  if(upper!==null&&lower>upper)throw new Error('Inconsistent width bounds: '+name);
  return {name,cnf,lower,upper,exactWidth:upper!==null&&upper===lower?upper:null,trials,novelty:'NOT_ASSESSED',scope:'RESOLUTION_ONLY'};
 });
}
