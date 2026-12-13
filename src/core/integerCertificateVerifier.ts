export function verifyIntegerCertificate(A: unknown,b: unknown,n: number,cert: unknown): boolean {
  if(!Number.isSafeInteger(n)||n<0||n>128||!Array.isArray(A)||!Array.isArray(b)||A.length!==b.length||A.length>4096||!Array.isArray(cert)||cert.length>10000)return false;
  const integer=(x:unknown):x is number=>typeof x==='number'&&Number.isSafeInteger(x);
  const gcd=(a:bigint,b:bigint):bigint=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
  const rows:bigint[][]=[];
  for(let i=0;i<A.length;i++){
    if(!Array.isArray(A[i])||A[i].length!==n||!A[i].every(integer)||!integer(b[i]))return false;
    rows.push([...A[i],b[i]].map(BigInt));
  }
  const index=(i:unknown):i is number=>integer(i)&&i>=0&&i<rows.length;
  for(const s of cert){
    if(!Array.isArray(s))return false;
    let row:bigint[];
    if(s.length===2&&s[0]==='floor'&&index(s[1])){
      const r=rows[s[1]],d=r.slice(0,n).reduce(gcd,0n)||1n;
      const v=r[n];row=[...r.slice(0,n).map(x=>x/d),v/d-(v<0n&&v%d!==0n?1n:0n)];
    }else if(s.length===5&&s[0]==='add'&&index(s[1])&&index(s[2])&&integer(s[3])&&integer(s[4])&&s[3]>0&&s[4]>0){
      const a=rows[s[1]],z=rows[s[2]],u=BigInt(s[3]),v=BigInt(s[4]);row=a.map((x,i)=>u*x+v*z[i]);
    }else return false;
    if(row.some(x=>x.toString(2).replace('-','').length>16384))return false;
    rows.push(row);
  }
  return rows.some(r=>r[n]<0n&&r.slice(0,n).every(x=>x===0n));
}
