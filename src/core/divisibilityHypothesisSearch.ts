const gcd=(a:bigint,b:bigint):bigint=>{while(b!==0n){const r=a%b;a=b;b=r;}return a<0n?-a:a;};
export function searchDivisibilityHypotheses(trainEnd=16,testEnd=128){
 if(!Number.isSafeInteger(trainEnd)||!Number.isSafeInteger(testEnd)||trainEnd<2||testEnd<=trainEnd||testEnd>4096)throw new Error('Invalid domain');
 const results=[];
 for(let exponent=2;exponent<=16;exponent++){
  let divisor=0n;
  const evaluate=(n:number)=>BigInt(n)**BigInt(exponent)-BigInt(n);
  for(let n=1;n<=trainEnd;n++)divisor=gcd(divisor,evaluate(n));
  if(divisor<=1n)continue;
  let counterexample:null|{n:number;remainder:string}=null;
  for(let n=trainEnd+1;n<=testEnd;n++){
   const remainder=evaluate(n)%divisor;
   if(remainder!==0n){counterexample={n,remainder:remainder.toString()};break;}
  }
  results.push({exponent,divisor:divisor.toString(),trainingDomain:[1,trainEnd],testDomain:[trainEnd+1,testEnd],counterexample,status:counterexample?'REFUTED':'HOLDS_ON_FINITE_DOMAIN',novelty:'NOT_ASSESSED',universalProof:false});
 }
 return results;
}
