import fs from 'node:fs';
const m=JSON.parse(fs.readFileSync(0,'utf8'));
let r;
if(m.op==="chain"){
 const x=await import('./trustedKernelChecker.mts');
 r=x.trustedVerifyAdditionChainBigInt(m.chain);
}else if(m.op==="width"){
 const x=await import('./certifiedResolutionEngine.mts');
 r=x.certifiedResolutionSearch(m.input,m.max_width,180,12000);
}else throw new Error('Unsupported XilonXs route');
console.log(JSON.stringify(r));
