
function parity(n,edges,odd=true){let f=[];for(let v=0;v<n;v++){const es=edges.map(([a,b],i)=>a===v||b===v?i:-1).filter(i=>i>=0);for(let z=0;z<(1<<es.length);z++){let p=0,c=0;for(let j=0;j<es.length;j++){let b=(z>>j)&1;p^=b;c|=1<<(2*es[j]+b)}if(p!==(odd&&v===0?1:0))f.push(c)}}return [...new Set(f)]}
function pop(x){let c=0;while(x){c++;x&=x-1}return c}
function game(n,f,w){const p3=Array.from({length:n},(_,i)=>3**i);const states=new Int32Array(3**n);const valid=[];for(let z=0;z<states.length;z++){let c=0,occ=0,code=z;for(let i=0;i<n;i++){const d=code%3;code=Math.floor(code/3);if(d){occ++;c|=1<<(2*i+d-1)}}if(occ>w+1)continue;valid.push({z,c,occ});if(f.some(cl=>(cl&c)===cl))states[z]=1}let change=true, rounds=0;while(change){change=false;rounds++;for(const {z,c,occ} of valid){if(states[z])continue;for(let i=0;i<n;i++){const d=(c>>(2*i))&3;if(d?states[z-d*p3[i]]:occ<w+1&&states[z+p3[i]]&&states[z+2*p3[i]]){states[z]=1;change=true;break}}}}return {refuted:!!states[0],positions:valid.length,winning:states.reduce((a,b)=>a+b,0),rounds,safe:valid.filter(({z})=>!states[z]).map(({z})=>z)}}
function saturation(n,f,w){const seen=new Set(f), index=Array.from({length:2*n},()=>[]), queue=[...seen];const parents=new Map();let checks=0;for(let i=0;i<queue.length;i++){const a=queue[i];if(!a)return {refuted:true,clauses:seen.size,checks,parents};for(let p=0;p<2*n;p++)if(a&(1<<p))for(const b of index[p^1]){checks++;const r=(a&~(1<<p))|(b&~(1<<(p^1)));if(seen.has(r)||pop(r)>w)continue;let ok=true;for(let q=0;q<2*n;q+=2)if(((r>>>q)&3)===3){ok=false;break}if(ok){queue.push(r);seen.add(r);parents.set(r,[a,b,p])}}for(let p=0;p<2*n;p++)if(a&(1<<p))index[p].push(a)}return {refuted:false,clauses:seen.size,checks}}

const fs=require('node:fs');
const graphs={C4:[[0,1],[1,2],[2,3],[3,0]],K4:[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]], K33:Array.from({length:9},(_,i)=>[Math.floor(i/3),i%3+3])};
const expected={C4:2,K4:4,K33:5};
const bundle=[];
const literals=(n,x)=>Array.from({length:2*n},(_,i)=>i).filter(i=>x&(1<<i)).map(i=>(i%2?-1:1)*(Math.floor(i/2)+1));
function makeTrace(n,parents){const trace=[],seen=new Map();function rec(r){if(seen.has(r))return seen.get(r);if(parents.has(r)){const [a,b,p]=parents.get(r);const u=rec(a),v=rec(b);trace.push({clause:literals(n,r),parents:[u,v],pivot:literals(n,1<<p)[0]})}else trace.push({clause:literals(n,r)});const i=trace.length-1;seen.set(r,i);return i}rec(0);return trace}
for(const [g,e] of Object.entries(graphs)){const n=e.length,F=parity(Math.max(...e.flat())+1,e,true),W=expected[g];const a=game(n,F.filter(x=>pop(x)<W),W-1),b=saturation(n,F.filter(x=>pop(x)<W),W-1);const c=game(n,F,W),d=saturation(n,F,W);if(a.refuted||b.refuted||!c.refuted||!d.refuted)throw Error(g);
const zero=parity(Math.max(...e.flat())+1,e,false);
bundle.push({name:g,edges:e,variables:n,width:W,formula:F.map(x=>literals(n,x)),cnfAllZeroCharges:zero.map(x=>literals(n,x)), lower:{safeTernaryCodes:a.safe,positions:a.positions,closureSize:b.clauses,pivotChecks:b.checks},upper:{trace:makeTrace(n,d.parents),positions:c.positions,searchClauses:d.clauses,pivotChecks:d.checks}});
}
fs.writeFileSync(process.argv[2]||'certificates.json',JSON.stringify(bundle,null,2)+'\n');

