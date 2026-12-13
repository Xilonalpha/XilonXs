'use strict';
const fs=require('node:fs');
const assert=require('node:assert/strict');
const key=c=>[...c].sort((a,b)=>a-b).join(',');
function verify(o) {
  const {name,edges,variables:n,width:w,formula:F,cnfAllZeroCharges:E,lower,upper}=o;
  assert.equal(edges.length,n); assert(Number.isInteger(n)&&n>=1&&n<=12);
  assert(Number.isInteger(w)&&w>=1&&w<=n);
  const verts=Math.max(...edges.flat())+1;
  const clause=c=>{assert(Array.isArray(c));const s=new Set(c); assert(s.size===c.length);for(const l of c)assert(Number.isInteger(l)&&Math.abs(l)>=1&&Math.abs(l)<=n&&!s.has(-l));return s};
  for(const f of [F,E]) for(const c of f) clause(c);
  const satisfied=(f,bits)=>f.every(c=>c.some(l=>Boolean(bits&(1<<(Math.abs(l)-1)))===(l>0)));
  for(let a=0;a<2**n;a++) for(const [f,odd] of [[F,true],[E,false]]) {
    const p=new Int8Array(verts);
    edges.forEach(([u,v],i)=>{if((a>>i)&1){p[u]^=1;p[v]^=1}});
    assert.equal(satisfied(f,a),p.every((bit,v)=>bit===Number(odd&&v===0)));
  }
  assert(satisfied(E,0));
  const keys=new Set(F.map(key));
  const trace=upper.trace;
  assert(trace.length&&trace.at(-1).clause.length===0);
  trace.forEach(({clause:c,parents,pivot},i)=>{
    const C=clause(c); assert(C.size<=w);
    if(!parents){assert(keys.has(key(C)));return}
    assert(parents.length===2&&parents.every(j=>Number.isInteger(j)&&j>=0&&j<i));
    const [A,B]=parents.map(j=>new Set(trace[j].clause));
    assert(A.delete(pivot)); assert(B.delete(-pivot));
    assert.equal(key(C),key(new Set([...A,...B])));
  });

  // Independent strategy checker; never resolves a clause.
  const allowed=new Set(lower.safeTernaryCodes);
  assert(allowed.size===lower.safeTernaryCodes.length&&allowed.has(0));
  const premises=F.filter(c=>c.length<=w-1), powers=Array.from({length:n},(_,i)=>3**i);
  for(const code of allowed){
    assert(Number.isInteger(code)&&code>=0&&code<3**n);
    const a=powers.map(p=>Math.floor(code/p)%3-1);
    const size=a.filter(x=>x>=0).length;
    assert(size<=w);
    for(const c of premises) assert(!c.every(l=>a[Math.abs(l)-1]===Number(l<0)));
    a.forEach((v,i)=>{
      if(v>=0) assert(allowed.has(code-(v+1)*powers[i]));
      else if(size<w) assert(allowed.has(code+powers[i])||allowed.has(code+2*powers[i]));
    });
  }
  return {name,width:w,derivedSteps:trace.filter(x=>!!x.parents).length,lowerStrategyStates:allowed.size,upperSteps:trace.length};
}
const certs=JSON.parse(fs.readFileSync(process.argv[2]||'certificates.json','utf8'));
assert.equal(certs.length,3);
for(const c of certs) console.log(JSON.stringify(verify(c)));
const corrupt=JSON.parse(JSON.stringify(certs[2]));
corrupt.lower.safeTernaryCodes=corrupt.lower.safeTernaryCodes.filter(c=>c!==0);
assert.throws(()=>verify(corrupt));
const wrongPivot=JSON.parse(JSON.stringify(certs[2]));
wrongPivot.upper.trace.at(-1).pivot=500;
assert.throws(()=>verify(wrongPivot));
console.log('PASS: independent certificate checks; missing empty state and wrong pivot rejected');
