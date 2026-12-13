import fs from 'node:fs';
import {exactResolutionWidth as before} from './before.mts';
import {exactResolutionWidth as after} from './after.mts';
import {verifyResolutionTrace} from './trace.mts';

const jobs=JSON.parse(fs.readFileSync(0,'utf8'));
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const results=jobs.map(({fixture,budget,input})=>{
  const result={fixture,budget};
  for (const [label,solver] of [['before',before],['after',after]]) {
    const run=solver(input,1,input.length+2,budget);
    const isProof=run.status==='REFUTED';
    // This independent checker is deliberately specific to the contradictory
    // unit fixture: all proof clauses are exactly the inputs and one empty
    // resolvent, whose parents are checked here, not taken on faith.
    const unitCheck=isProof && input.some(x=>same(x,[1])) && input.some(x=>same(x,[-1]))
      && same(run.proof,[...input,[]]);
    const traceCheck=label==='after' && isProof
      ? verifyResolutionTrace(input,run.trace,1) : null;
    result[label]={status:run.status,pairs:run.pairsExamined,unit_check:unitCheck,trace_check:traceCheck};
  }
  return result;
});
process.stdout.write(JSON.stringify(results));
