export function certifyPowerDivisibility(k:number,d:string){
 if(!Number.isSafeInteger(k)||k<2||k>64||typeof d!=='string'||! /^[1-9][0-9]{0,255}$/.test(d))throw new Error('Invalid certificate parameters');
 const divisor=BigInt(d);
 let row=Array.from({length:k+1},(_,n)=>BigInt(n)**BigInt(k)-BigInt(n));
 const differences:string[]=[];
 while(row.length){differences.push(row[0].toString());row=row.slice(1).map((v,i)=>v-row[i]);}
 return {schema:'xilon.newton.divisibility/v1',k,d,differences,status:differences.every(v=>BigInt(v)%divisor===0n)?'CERTIFIED_ALL_INTEGERS':'NOT_CERTIFIED',novelty:'KNOWN_METHOD'};
}
export function verifyPowerDivisibility(c:unknown):boolean{
 if(!c||typeof c!=='object')return false;
 const x=c as ReturnType<typeof certifyPowerDivisibility>;
 if(x.schema!=='xilon.newton.divisibility/v1'||x.status!=='CERTIFIED_ALL_INTEGERS'||!Array.isArray(x.differences))return false;
 try{
  if(!Number.isSafeInteger(x.k)||x.k<2||x.k>64||typeof x.d!=='string'||! /^[1-9][0-9]{0,255}$/.test(x.d)||x.differences.length!==x.k+1)return false;
  if(x.differences.some(v=>typeof v!=='string'||! /^-?[0-9]{1,256}$/.test(v)||BigInt(v)%BigInt(x.d)!==0n))return false;
  for(let n=0;n<=x.k;n++){
   let bin=1n,sum=0n;
   for(let j=0;j<=n;j++){sum+=bin*BigInt(x.differences[j]);bin=bin*BigInt(n-j)/BigInt(j+1);}
   if(sum!==BigInt(n)**BigInt(x.k)-BigInt(n))return false;
  }
  return true;
 }catch{return false;}
}
