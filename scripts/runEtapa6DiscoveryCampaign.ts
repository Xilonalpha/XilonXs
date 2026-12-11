import { runEtapa6DiscoveryCampaign } from '../src/core/etapa6DiscoveryCampaign';

function main() {
  console.log('=== XILONAI ETAPA 6: CAMPANIE DE DESCOPERIRE ȘTIINȚIFICĂ ORIGINALĂ ===');
  const res = runEtapa6DiscoveryCampaign();
  console.log(`Campanie ID: ${res.campaignId}`);
  console.log(`Lean 4.14.0 Audit: ${res.leanAudit.totalTheoremsAudited} teoreme (${res.leanAudit.prior46TheoremsCount} anterioare + ${res.leanAudit.etapa6NewTheoremsCount} Etapa 6)`);
  console.log(`  sorry=${res.leanAudit.sorryCount}, axiome nestandard=${res.leanAudit.customAxiomCount}`);
  console.log(`  discrepante documentate onest=${res.leanAudit.discrepanciesFoundInAudit.length}`);
  console.log(`Prioritate 1 (Sierpinski 5/n mod 1260): ${res.priority1SierpinskiErdos.sierpinskiMod1260.coveredCoprimeCount}/${res.priority1SierpinskiErdos.sierpinskiMod1260.coprimeResiduesCount} clase coprime acoperite (${res.priority1SierpinskiErdos.sierpinskiMod1260.coprimeCoveragePercent}%)`);
  console.log(`Prioritate 2 (BSW & Z_m-Tseitin): ${res.priority2ProofComplexity.tseitinBswCutStudies.length} topologii BSW + ${res.priority2ProofComplexity.cyclicTseitinZmGeneralization.length} moduli Z_m`);
  console.log(`Prioritate 3 (SPDR Addition Chains): n=12509 valid=${res.priority3AdditionChains.clift12509Analysis.valid}, isStar=${res.priority3AdditionChains.clift12509Analysis.dependencyGraph.isStarChain}, familie SPDR=${res.priority3AdditionChains.spdr12509Family.length}`);
  console.log('Registru originalitate:', JSON.stringify(res.countsByOriginalityStatus));
  console.log(`Manuscrise generate: ${res.manuscriptsGenerated.map((m) => m.filename).join(', ')}`);
  console.log(`Raport: ${res.reportMdPath}`);
}

main();
