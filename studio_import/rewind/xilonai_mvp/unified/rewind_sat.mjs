import fs from 'node:fs';
import {solveCdcl,verifyRupCertificate} from './cdclSolver.mts';
const models=JSON.parse(fs.readFileSync(0,'utf-8'));
const out={};
for(const [direction,cnf] of Object.entries(models)){
  const s=solveCdcl(cnf,20000);
  const c=s.status==='UNSAT' ? verifyRupCertificate(cnf,s.rupText) : null;
  out[direction]={solver:s.status,rup:c?.verified===true,steps:c?.checkedSteps??0};
}
console.log(JSON.stringify(out));
