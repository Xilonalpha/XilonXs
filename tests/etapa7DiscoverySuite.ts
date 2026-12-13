import assert from 'assert';
import fs from 'fs';
import path from 'path';
import { runCompleteLeanTheoremAudit } from '../src/core/leanTheoremAudit';
import {
  runAllEtapa7DiscoverySearches,
  runBswZmGeneralizationStudy,
  runSierpinskiMod278460Analysis,
  runSpdrUniversalEtapa7Study,
} from '../src/core/discoverySearchesEtapa7';
import { runEtapa7DiscoveryCampaign } from '../src/core/etapa7DiscoveryCampaign';
import { validateOmxfDocument } from '../src/core/universalOpenExchangeFormat';

async function runTests() {
  console.log('--- TEST SUITE ETAPA 7: TEOREME GENERALE LEAN 4, MOD 278460, BSW ARBITRAR, SPDR ∀ k ≥ 0 ---');

  console.log('[START] Lean compilation and axiom audit');
  // 1. Audit complet al tuturor celor 4 module Lean 4
  const audit = runCompleteLeanTheoremAudit({ includeEtapa6: true, includeEtapa7: true });
  console.log('[Lean audit]', JSON.stringify(audit.filesAudited, null, 2));
  assert.strictEqual(audit.leanBinaryAvailable, true, 'Lean 4 trebuie să fie disponibil');
  assert.strictEqual(audit.unknownAxiomCount, 0, 'Every theorem requires explicit axiom evidence');
  assert.strictEqual(audit.filesAudited.length, 4, 'Trebuie auditate toate cele 4 fișiere Lean 4');
  assert(
    audit.filesAudited.every((f) => f.compiledExitZero),
    'Toate cele 4 fișiere Lean 4 trebuie să compileze cu Exit 0'
  );
  assert.strictEqual(audit.sorryCount, 0, 'Zero sorry permis în toate modulele Lean 4');
  assert.strictEqual(audit.customAxiomCount, 0, 'Zero axiome nestandard permis în #print axioms');
  assert.strictEqual(
    audit.unresolvedDiscrepanciesCount,
    0,
    'Toate cele 4 discrepanțe semantice din auditul anterior trebuie să fie rezolvate în Etapa 7'
  );
  assert(audit.etapa7NewTheoremsCount >= 30, 'Modulul Etapa 7 trebuie să conțină teoremele generale și lemele de suport');
  assert(audit.centralTheoremsCount >= 20, 'Trebuie clasificate distinct teoremele centrale');
  assert.strictEqual(
    audit.centralTheoremsCount + audit.helperLemmasCount,
    audit.totalTheoremsAudited,
    'Suma CENTRAL_THEOREM + HELPER_LEMMA trebuie să egaleze totalul teoremelor'
  );

  const requiredCentralEtapa7 = [
    'XilonaiEtapa7.sierpinski_5n_mod1260_eq1_mod278460_reduction',
    'XilonaiEtapa7.sierpinski_n_eq1_impossible',
    'XilonaiEtapa7.sierpinski_mod1_no_r1_r2_covering',
    'XilonaiEtapa7.sierpinski_linear_pair_remainder_nonpos',
    'XilonaiEtapa7.erdos_straus_mod4_eq2_egyptian3',
    'XilonaiEtapa7.erdos_straus_mod8_eq5_egyptian3',
    'XilonaiEtapa7.bsw_cyclic_tseitin_width_lower_bound',
    'XilonaiEtapa7.resolution_bsw_width_lower_bound',
    'XilonaiEtapa7.spdr_compile_valid_and_exact',
    'XilonaiEtapa7.spdr_universal_doubling_extension',
    'XilonaiEtapa7.spdr_clift12509_all_k',
    'XilonaiEtapa7.farkas_multi_row_unsat_universal',
  ];
  const theoremByFullName = new Map(audit.theorems.map((t) => [t.fullName, t]));
  for (const name of requiredCentralEtapa7) {
    const rec = theoremByFullName.get(name);
    assert(rec, `Teorema centrală Etapa 7 lipsă: ${name}`);
    assert.strictEqual(rec.theoremTier, 'CENTRAL_THEOREM', `${name} trebuie să fie CENTRAL_THEOREM`);
    assert.strictEqual(rec.hasSorry, false, `${name} nu poate conține sorry`);
    assert.strictEqual(rec.usesCustomAxiom, false, `${name} nu poate folosi axiome nestandard`);
  }
  console.log(
    `[PASS] Lean 4 Full Audit (4 fișiere): ${audit.totalTheoremsAudited} teoreme (${audit.centralTheoremsCount} centrale, ${audit.helperLemmasCount} auxiliare), 0 sorry, 0 custom axioms, 0 discrepanțe nerezolvate.`
  );

  // 2. Sierpiński 5/n analiza completă mod 278460
  const s = runSierpinskiMod278460Analysis();
  assert.strictEqual(s.modulus, 278460);
  assert.strictEqual(s.coprimeClassesIn1Mod1260, 192);
  assert.strictEqual(s.coveredIn1Mod1260By15Rules, 150);
  assert.strictEqual(s.uncoveredCoreCount, 42);
  assert.deepStrictEqual(s.uncoveredCore13, [1, 2, 3, 7, 9, 10]);
  assert.deepStrictEqual(s.uncoveredCore17, [1, 2, 5, 6, 7, 9, 15]);
  assert.strictEqual(s.totalCoprimeResiduesMod278460, 55296);
  assert.strictEqual(s.totalCoprimeCoveredMod278460, 55254);
  assert.strictEqual(s.rules15.length, 15);
  assert.strictEqual(s.all15RulesAlgebraicallyAndBigIntVerified, true);
  assert(s.rules15.every((r) => r.bigintChecksPassed === 30));
  console.log(
    `[PASS] Sierpiński mod 278460: 150/192 din 1 mod 1260, 55254/55296 total (${s.totalCoprimeCoveragePercent}%), nucleu exact 42 = Core13 × Core17, 15/15 reguli BigInt verificate.`
  );

  // 3. BSW general & Z_m-Tseitin pe familii arbitrare + Farkas multi-linie
  const b = runBswZmGeneralizationStudy();
  assert.strictEqual(b.graphFamilyStudies.length, 6);
  assert.strictEqual(b.allGraphFamiliesVerified, true);
  assert(
    b.graphFamilyStudies.every(
      (g) =>
        g.isConnected &&
        g.isLoopFree &&
        g.bswBalancedCutLowerBound >= 2 &&
        g.properSubsetsCheckedForZmSat.length === 4 &&
        g.properSubsetsCheckedForZmSat.every(
          (z) => z.allProperSubsetsSatisfiable && z.totalNonzeroChargeUnsatVerified
        )
    )
  );
  assert.strictEqual(b.multiRowFarkasChecks.length, 3);
  assert.strictEqual(b.allMultiRowFarkasVerified, true);
  console.log(
    `[PASS] BSW & Z_m-Tseitin: 6 familii arbitrare de grafuri verificate pe m ∈ {2,3,5,7} + 3/3 sisteme Farkas multi-linie certificate UNSAT.`
  );

  // 4. SPDR constructiv ∀ k ≥ 0 + aliniere onestă cu Knuth/Hansen/Clift
  const sp = runSpdrUniversalEtapa7Study();
  assert.strictEqual(sp.baseExponent, 12509);
  assert.strictEqual(sp.exactK0Verification.additionCount, 12525);
  assert.strictEqual(sp.exactK0Verification.excessAboveScholz, 0);
  assert.strictEqual(sp.exactK0Verification.allStepsStrictlyInBoundsValid, true);
  assert.strictEqual(sp.exactK0Verification.lastEqualsTwoPowNMinusOneExactBigInt, true);
  assert.strictEqual(sp.modularVerificationRange.instancesChecked, 1001);
  assert.strictEqual(sp.modularVerificationRange.allFormulaAndModularChecksPassed, true);
  assert.strictEqual(sp.literatureAlignmentAudit.is12509HansenChain, true);
  assert.strictEqual(sp.literatureAlignmentAudit.smallestNonHansenNumber, 5784689);
  assert.strictEqual(sp.literatureAlignmentAudit.honestClassification, 'EXTENSIE_REZULTAT_CUNOSCUT');
  console.log(
    `[PASS] SPDR ∀ k ≥ 0: k=0 BigInt exact (12525 adunări, exces 0), k=0..1000 mod 2^61-1 PASS, literatură Knuth/Hansen/Clift aliniată onest.`
  );

  // 5. Campanie completă Etapa 7 + audit independent al tuturor celor 6 manuscrise + validare OMXF v1
  const bundle = runAllEtapa7DiscoverySearches();
  assert.strictEqual(bundle.sierpinskiMod278460.uncoveredCoreCount, 42);

  const campaign = runEtapa7DiscoveryCampaign();
  assert.strictEqual(campaign.bingoClassification, 'BINGO_INTERMEDIAR');
  assert(fs.existsSync(campaign.checkpointPath));
  assert(fs.existsSync(campaign.failedAttemptsPath));
  assert(fs.existsSync(campaign.manuscriptAuditPath));
  assert(fs.existsSync(campaign.reportMdPath));
  assert(fs.existsSync(campaign.reportJsonPath));
  assert.strictEqual(campaign.manuscriptsGenerated.length, 3);
  assert(campaign.manuscriptAudit.manuscriptsAudited >= 6, 'Trebuie auditate toate cele 6 manuscrise (01..06)');
  assert.strictEqual(
    campaign.manuscriptAudit.totalDiscrepancies,
    0,
    `Auditul independent al manuscriselor trebuie să aibă 0 discrepanțe (găsite: ${JSON.stringify(
      campaign.manuscriptAudit.items.filter((i) => !i.passed)
    )})`
  );
  assert.strictEqual(campaign.manuscriptAudit.allPassed, true);

  const omxfPath = path.resolve(process.cwd(), 'research_archive', 'xilon_open_exchange_v1.json');
  if (fs.existsSync(omxfPath)) {
    const omxf = JSON.parse(fs.readFileSync(omxfPath, 'utf-8'));
    const omxfVal = validateOmxfDocument(omxf);
    assert.strictEqual(omxfVal.valid, true, `OMXF v1 invalid: ${omxfVal.errors.join('; ')}`);
    assert(omxf.etapa7DiscoveryExtension, 'OMXF v1 trebuie să includă extensia Etapa 7');
  }
  console.log(
    `[PASS] Campanie Etapa 7 completă: ${campaign.manuscriptAudit.manuscriptsPassed}/${campaign.manuscriptAudit.manuscriptsAudited} manuscrise auditate fără discrepanțe, rapoarte și OMXF v1 validate.`
  );
}

runTests().catch((err) => {
  console.error('ETAPA 7 TEST SUITE FAILED:', err);
  process.exit(1);
});
