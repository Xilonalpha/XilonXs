import path from 'path';
import { runEtapa8DiscoveryCampaign } from '../src/core/etapa8DiscoveryCampaign';

function main() {
  const archiveDir = path.resolve(process.cwd(), 'research_archive');
  console.log('=== XILONAI — ETAPA 8: AUDIT MATEMATIC ADVERSARIAL & CERCETARE ORIGINALĂ ===');
  const result = runEtapa8DiscoveryCampaign({ archiveDir });

  console.log(`Campanie ID: ${result.campaignId}`);
  console.log(`Clasificare: ${result.bingoClassification}`);
  console.log(
    `Audit Adversarial Lean 4: ${result.adversarialLeanAudit.totalTheoremsAudited} teoreme (${result.adversarialLeanAudit.prior211TheoremsCount} anterioare + ${result.adversarialLeanAudit.etapa8NewTheoremsCount} noi, ${result.adversarialLeanAudit.centralTheoremsCount} centrale), ${result.adversarialLeanAudit.sorryCount} sorry, ${result.adversarialLeanAudit.customAxiomCount} axiome nestandard, ${result.adversarialLeanAudit.circularDependencyCyclesCount} cicluri.`
  );
  console.log(
    `Sierpiński Core42: ${result.discovery.sierpinski.core42SmallestPrimes.solvedAndBigIntVerifiedCount}/42 BigInt, ${result.discovery.sierpinski.core42SmallestPrimes.z3VerifiedCount}/42 Z3, ${result.discovery.sierpinski.core42SmallestPrimes.cvc5VerifiedCount}/42 cvc5 (tripleOK=${result.discovery.sierpinski.core42SmallestPrimes.all42VerifiedTripleIndependent}).`
  );
  console.log(
    `Sierpiński Ridicare Modulară (7 prime secundare): densitate neacoperită în 1 mod 1260 redusă ${result.discovery.sierpinski.secondaryPrimeLifting.uncoveredDensityIn1Mod1260BeforePercent}% -> ${result.discovery.sierpinski.secondaryPrimeLifting.uncoveredDensityIn1Mod1260AfterPercent}%.`
  );
  console.log(
    `Lanțuri de Adunare (independent de Kernel): ${result.discovery.additionChains.canonicalDagTopologyAnalysis.targetsAnalyzed} ținte analizate, ${result.discovery.additionChains.canonicalDagTopologyAnalysis.uniqueCanonicalTopologies} topologii DAG canonice unice, allStrictBounded=${result.discovery.additionChains.canonicalDagTopologyAnalysis.allStrictInBoundsAndHammingBounded}.`
  );
  console.log(
    `Proof Complexity & P vs NP: ${result.discovery.proofComplexity.benchmarks.length} benchmark-uri, allExternalVerifiersConsistent=${result.discovery.proofComplexity.allExternalVerifiersConsistent}.`
  );
  console.log(
    `Audit Manuscrise: ${result.manuscriptAuditAll9.manuscriptsPassed}/${result.manuscriptAuditAll9.manuscriptsAudited} promovate, ${result.manuscriptAuditAll9.totalLeanReferencesChecked} referințe Lean 4 verificate, ${result.manuscriptAuditAll9.totalDiscrepancies} discrepanțe.`
  );
  console.log(`Raport generat: ${result.reportMdPath}`);
}

main();
