export function searchBinaryWeightHypotheses(trainEnd=32,testEnd=256){
  if(!Number.isSafeInteger(trainEnd)||!Number.isSafeInteger(testEnd)||trainEnd<4||testEnd<=trainEnd||testEnd>4096)throw new Error('Invalid search bounds');
  const weight=(x:bigint)=>x.toString(2).replace(/0/g,'').length;
  const results=[];
  for(let base=3;base<=15;base+=2){
    let x=1n;
    const values:number[]=[];
    for(let n=0;n<=testEnd;n++){values.push(weight(x));x*=BigInt(base);}
    // Infer a rational linear upper envelope from training observations only.
    for(const denominator of [1,2,4,8]){
      let numerator=0;
      for(let n=1;n<=trainEnd;n++)numerator=Math.max(numerator,Math.ceil((values[n]-1)*denominator/n));
      let counterexample:null|{n:number;weight:number;bound:number}=null;
      for(let n=trainEnd+1;n<=testEnd;n++){
        const bound=1+Math.floor(n*numerator/denominator);
        if(values[n]>bound){counterexample={n,weight:values[n],bound};break;}
      }
      results.push({base,numerator,denominator,intercept:1,trainingDomain:[1,trainEnd],testDomain:[trainEnd+1,testEnd],counterexample,status:counterexample?'REFUTED':'HOLDS_ON_FINITE_DOMAIN',provenance:'DATA_INFERRED_TEMPLATE',novelty:'NOT_ASSESSED'});
    }
  }
  return results;
}
