import assert from 'node:assert/strict';
import { runDivisibilityResearch } from '../src/core/divisibilityResearchPipeline';
import { certifyPowerDivisibility,verifyPowerDivisibility } from '../src/core/divisibilityCertificate';
const rows=runDivisibilityResearch();
assert.equal(rows.length,15);
for(const row of rows){
 assert.equal(row.universalProof,true);
 assert.equal(row.leanVerified,false);
 assert.ok(row.certificate);
 assert.ok(verifyPowerDivisibility(row.certificate));
 const altered={...row.certificate,differences:[...row.certificate.differences]};
 altered.differences[0]='1';
 assert.equal(verifyPowerDivisibility(altered),false);
 for(let n=-100;n<=100;n++)assert.equal((BigInt(n)**BigInt(row.exponent)-BigInt(n))%BigInt(row.divisor),0n);
}
assert.equal(verifyPowerDivisibility(certifyPowerDivisibility(2,'3')),false);
assert.equal(verifyPowerDivisibility(certifyPowerDivisibility(3,'6')),true);
console.log('[PASS] divisibility research pipeline');
