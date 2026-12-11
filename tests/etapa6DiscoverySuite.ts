import assert from 'assert';
import fs from 'fs';
import { runCompleteLeanTheoremAudit } from '../src/core/leanTheoremAudit';
import { runEtapa6DiscoveryCampaign } from '../src/core/etapa6DiscoveryCampaign';
import {
  CLIFT_12509_NONSTAR_CHAIN,
  runAdditionChainsEtapa6Discovery,
  runProofComplexityEtapa6Discovery,
  runSierpinskiAndErdosStrausDiscovery,
} from '../src/core/discoverySearchesEtapa6';
import { EIGHT_DIRECTIONS_TRIAGE, PRIMARY_LITERATURE_DEC_2026 } from '../src/core/literatureAndDirections2026';

async function runTests() {
  console.log('--- TEST SUITE ETAPA 6: DESCOPERIRE ȘTIINȚIFICĂ & AUDIT LEAN 4 ---');

  // 1. Audit complet al tuturor teoremelor Lean 4 (46 anterioare + 55 Etapa 6 = 101)
  const audit = runCompleteLeanTheoremAudit({ includeEtapa6: true });
  assert.strictEqual(audit.leanBinaryAvailable, true, 'Lean 4 trebuie să fie disponibil în sandbox');
  assert.strictEqual(audit.prior46TheoremsCount, 46, 'Trebuie auditate exact cele 46 teoreme anterioare');
  assert.strictEqual(audit.etapa6NewTheoremsCount, 55, 'Trebuie auditate toate cele 55 teoreme noi Etapa 6');
  assert.strictEqual(audit.totalTheoremsAudited, 101);
  assert.strictEqual(audit.sorryCount, 0, 'Zero sorry permis în toate modulele Lean 4');
  assert.strictEqual(audit.customAxiomCount, 0, 'Zero axiome nestandard permis în #print axioms');
  assert(audit.filesAudited.every((f) => f.compiledExitZero), 'Toate fișierele Lean 4 trebuie să compileze cu Exit 0');
  assert(audit.discrepanciesFoundInAudit.length >= 4, 'Discrepanțele reale identificate trebuie documentate explicit');
  console.log(`[PASS] Lean 4 Audit: ${audit.totalTheoremsAudited} teoreme (#print axioms valid, 0 sorry, 0 custom axioms).`);

  // 2. Literatură Dec 2026 și maxim 3 direcții prioritare
  assert(PRIMARY_LITERATURE_DEC_2026.length >= 10);
  const selectedPriorities = EIGHT_DIRECTIONS_TRIAGE.filter((d) => d.selectedAsPriority);
  const distinctRanks = new Set(selectedPriorities.map((d) => d.priorityRank));
  assert(distinctRanks.size <= 3, 'Maximum 3 ranguri de prioritate distincte');
  console.log(`[PASS] Triaj 8 direcții & ${PRIMARY_LITERATURE_DEC_2026.length} surse primare verificate.`);

  // 3. Prioritatea 1: Sierpinski 5/n mod 1260 & Mordell mod 278460
  const p1 = runSierpinskiAndErdosStrausDiscovery();
  assert.strictEqual(p1.sierpinskiMod1260.coprimeResiduesCount, 288);
  assert.strictEqual(p1.sierpinskiMod1260.coveredCoprimeCount, 287);
  assert.deepStrictEqual(p1.sierpinskiMod1260.uncoveredCoprimeResidues, [1]);
  assert.strictEqual(p1.sierpinskiMod1260.rules.length, 9);
  assert.strictEqual(p1.sierpinskiMod1260.allSamplesExactVerified, true);
  assert(
    p1.sierpinskiExtendedLiftingMod278460.newlyDiscoveredFamilies.every((f) => f.verifiedSamples >= 20),
    'Familiile noi 145k+16, 145k+71 și 23940k+22681 trebuie verificate exact în BigInt'
  );
  console.log(`[PASS] Prioritate 1 Sierpinski 5/n: 287/288 clase coprime mod 1260 acoperite + 3 familii noi verificate.`);

  // 4. Prioritatea 2: BSW Cut-Parity & Z_m-Tseitin
  const p2 = runProofComplexityEtapa6Discovery();
  assert(p2.tseitinBswCutStudies.every((r) => r.minOddSubsetCutWidth >= 1 && r.cdclStatus === 'UNSAT'));
  assert(p2.cyclicTseitinZmGeneralization.every((r) => r.theoreticalUnsat && r.directModularSearchUnsatVerified));
  console.log(`[PASS] Prioritate 2 Proof Complexity: BSW invariant și Z_m-Tseitin (m=2,3,5,7) verificate exhaustiv.`);

  // 5. Prioritatea 3: Non-star Clift 12509 & SPDR
  const p3 = runAdditionChainsEtapa6Discovery();
  assert.strictEqual(p3.clift12509Analysis.valid, true);
  assert.strictEqual(p3.clift12509Analysis.length, 17);
  assert.strictEqual(p3.clift12509Analysis.dependencyGraph.isStarChain, false);
  assert.strictEqual(CLIFT_12509_NONSTAR_CHAIN[CLIFT_12509_NONSTAR_CHAIN.length - 1], 12509);
  assert(p3.spdr12509Family.every((row) => row.scholzDeficit === 0 && row.bigIntVerifiedMersenneTailCheck));
  assert(p3.spdrParallelBranchCounterexampleSearch.negativeBoundaryExamples.length >= 2);
  console.log(`[PASS] Prioritate 3 SPDR Addition Chains: 12509 (len 17, non-star), deficit 0 pe familia 12509*2^k, 2 contraexemple negative.`);

  // 6. Campanie completă + manuscrise + checkpoint + tentative eșuate
  const campaign = runEtapa6DiscoveryCampaign();
  assert(fs.existsSync(campaign.checkpointPath));
  assert(fs.existsSync(campaign.failedAttemptsPath));
  assert(fs.existsSync(campaign.reportMdPath));
  assert(fs.existsSync(campaign.reportJsonPath));
  assert.strictEqual(campaign.manuscriptsGenerated.length, 3);
  for (const m of campaign.manuscriptsGenerated) {
    assert(fs.existsSync(m.absPath), `Manuscris lipsă: ${m.absPath}`);
  }
  console.log(`[PASS] Campanie completă, rapoarte, checkpoint și ${campaign.manuscriptsGenerated.length} manuscrise generate.`);
}

runTests().catch((err) => {
  console.error('ETAPA 6 TEST SUITE FAILED:', err);
  process.exit(1);
});
