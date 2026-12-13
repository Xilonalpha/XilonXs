import fs from 'node:fs';
import {parseDimacs} from '../engine/cdclSolver.mts';
import {verifyDratCertificate,verifyLratCertificate} from './dratLratEngine.mts';
const req=JSON.parse(fs.readFileSync(0,'utf8'));
const c=parseDimacs(req.cnf);
if(c.numVars>5000 || c.clauses.length>30000 || c.clauses.some(x=>x.length>512))
 throw new Error('DIMACS outside proof verification limits');
const r=req.format==='lrat'?verifyLratCertificate(c,req.proof):verifyDratCertificate(c,req.proof);
console.log(JSON.stringify({variables:c.numVars,clauses:c.clauses.length,checks:r}));
