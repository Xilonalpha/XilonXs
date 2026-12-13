import { searchBinaryWeightHypotheses } from './binaryHypothesisSearch';

export function refineBinaryHypotheses(trainEnd=32,firstTestEnd=256,finalEnd=512){
  if(!Number.isSafeInteger(finalEnd)||finalEnd<=firstTestEnd||finalEnd>4096)throw new Error('Invalid refinement domain');
  const initial=searchBinaryWeightHypotheses(trainEnd,firstTestEnd);
  const updated=searchBinaryWeightHypotheses(firstTestEnd,finalEnd);
  return initial.map(original=>{
    const revised=updated.find(x=>x.base===original.base&&x.denominator===original.denominator);
    if(!revised)throw new Error('Missing matching hypothesis');
    return {original,revised,changed:original.numerator!==revised.numerator,
      originalCounterexamplePreserved:original.counterexample,
      provenance:'DATA_INFERRED_TEMPLATE',novelty:'NOT_ASSESSED',
      literature:'NOT_CHECKED',universalProof:false};
  });
}
