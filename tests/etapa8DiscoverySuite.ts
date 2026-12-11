import assert from 'assert';
import fs from 'fs';
import path from 'path';
import { runEtapa8DiscoveryCampaign } from '../src/core/etapa8DiscoveryCampaign';
import { validateOmxfDocument } from '../src/core/universalOpenExchangeFormat';

function runEtapa8Tests() {
  console.log('=== XILONAI — ETAPA 8 ADVERSARIAL AUDIT & ORIGINAL RESEARCH TEST SUITE ===');
  const archiveDir = path.resolve(process.cwd(), 'research_archive');
  const res = runEtapa8DiscoveryCampaign({ archiveDir });

  // 1. Honest classification (never unjustified BINGO MONDIAL)
  assert.strictEqual(res.bingoClassification, 'BINGO_INTERMEDIAR');

  // 2. Exhaustive Lean 4 Adversarial Audit of all 288 theorems (211 prior + 77 Stage 8)
  const aud = res.adversarialLeanAudit;
  assert.strictEqual(aud.leanBinaryAvailable, true, 'Lean 4 binary must be live and verified');
  assert.strictEqual(aud.filesAudited.length, 5, 'All 5 Lean 4 files must be audited');
  assert.ok(
    aud.filesAudited.every((f) => f.compiledExitZero),
    'All 5 Lean 4 files must compile cleanly with exit code 0'
  );
  assert.strictEqual(aud.prior211TheoremsCount, 211, 'All 211 prior theorems must be accounted for');
  assert.strictEqual(aud.etapa8NewTheoremsCount, 77, 'All 77 Stage 8 theorems must be accounted for');
  assert.strictEqual(aud.totalTheoremsAudited, 288, 'Total audited Lean 4 theorems must be 288');
  assert.strictEqual(aud.sorryCount, 0, 'Zero sorry allowed across all 288 theorems');
  assert.strictEqual(aud.customAxiomCount, 0, 'Zero custom axioms allowed across all 288 theorems');
  assert.strictEqual(aud.circularDependencyCyclesCount, 0, 'Zero circular dependencies in theorem DAG');

  // Verify every single theorem has an explicit verdict & domain classification
  assert.strictEqual(aud.theorems.length, 288);
  const byFull = new Map(aud.theorems.map((t) => [t.fullName, t]));

  // Verify the ChatGPT-flagged theorem is explicitly flagged & remediated
  const sierMod1Old = byFull.get('XilonaiEtapa7.sierpinski_mod1_no_r1_r2_covering');
  assert.ok(sierMod1Old, 'sierpinski_mod1_no_r1_r2_covering must exist in registry');
  assert.strictEqual(
    sierMod1Old.verdict,
    'AUDIT_FLAG_REMEDIATED_IN_ETAPA8',
    'Stage 7 k=0 theorem must be flagged as AUDIT_FLAG_REMEDIATED_IN_ETAPA8'
  );

  // Verify all key Stage 8 central theorems exist and are verified with zero sorry/custom axioms
  const requiredEtapa8Theorems = [
    'XilonaiEtapa8.intPoly_eq_all_of_all_ge',
    'XilonaiEtapa8.sierpinski_mod1_no_int_poly_nonzero_const_covering_ge',
    'XilonaiEtapa8.sierpinski_mod1_no_nonneg_poly_covering_ge',
    'XilonaiEtapa8.sierpinski_5n_inf_family1_mod4_eq3',
    'XilonaiEtapa8.sierpinski_5n_inf_family2_mod5_eq3',
    'XilonaiEtapa8.sierpinski_5n_inf_family3_mod5_eq4',
    'XilonaiEtapa8.restrict_refutation',
    'XilonaiEtapa8.lift_restricted_proof_bounded',
    'XilonaiEtapa8.substitute_unit_proof',
    'XilonaiEtapa8.bsw_treelike_size_width_lower_bound',
    'XilonaiEtapa8.farkas_rational_certificate_soundness',
    'XilonaiEtapa8.farkas_1d_complete_alternative_Q',
    'XilonaiEtapa8.validAddList_exponential_upper_bound',
    'XilonaiEtapa8.validAddList_hamming_le_two_pow_nondoublings_strict',
    'XilonaiEtapa8.validAddList_append_doublings_universal',
  ];
  for (const fullName of requiredEtapa8Theorems) {
    const rec = byFull.get(fullName);
    assert.ok(rec, `Missing required Stage 8 theorem ${fullName}`);
    assert.strictEqual(rec.hasSorry, false, `${fullName} must have zero sorry`);
    assert.strictEqual(rec.usesCustomAxiom, false, `${fullName} must use zero custom axioms`);
    assert.ok(
      rec.verdict === 'VERIFIED_EXACT_MATCH' || rec.verdict === 'VERIFIED_WITH_EXPLICIT_SCOPE_BOUNDARY',
      `${fullName} must have verified verdict, got ${rec.verdict}`
    );
  }

  // 3. Sierpinski k>=1 separation, pole-cancelling counterexample, modular lifting & 42/42 Core42 triple-verified
  const s = res.discovery.sierpinski;
  assert.strictEqual(
    s.k0VsKGe1Separation.poleCancellationCounterexample.evaluatedAtK1To5Positive,
    true,
    'Pole-cancelling Z[k] counterexample must be strictly positive for sample k >= 1'
  );
  assert.strictEqual(s.infinitePrimeFamiliesLeanVerified.length, 3);
  assert.strictEqual(s.core42SmallestPrimes.totalClassesInCore, 42);
  assert.strictEqual(s.core42SmallestPrimes.solvedAndBigIntVerifiedCount, 42);
  assert.strictEqual(s.core42SmallestPrimes.z3VerifiedCount, 42);
  assert.strictEqual(s.core42SmallestPrimes.cvc5VerifiedCount, 42);
  assert.strictEqual(
    s.core42SmallestPrimes.all42VerifiedTripleIndependent,
    true,
    'All 42 Core42 smallest primes must be triple-verified via BigInt + Z3 + cvc5'
  );
  assert.ok(
    s.secondaryPrimeLifting.uncoveredDensityIn1Mod1260AfterPercent <
      s.secondaryPrimeLifting.uncoveredDensityIn1Mod1260BeforePercent,
    'Secondary prime lifting must strictly reduce uncovered density in 1 mod 1260'
  );

  // 4. Addition-Chain study (Kernel-independent)
  const ac = res.discovery.additionChains;
  assert.ok(ac.canonicalDagTopologyAnalysis.targetsAnalyzed >= 256);
  assert.strictEqual(ac.canonicalDagTopologyAnalysis.allStrictInBoundsAndHammingBounded, true);
  assert.ok(ac.nineSmallStepAndHardFamiliesStudy.length >= 4);

  // 5. Proof Complexity & P vs NP study across all 7 real verifiers
  const pc = res.discovery.proofComplexity;
  assert.strictEqual(pc.benchmarks.length, 6);
  assert.strictEqual(
    pc.allExternalVerifiersConsistent,
    true,
    'All 6 P vs NP benchmarks must agree across all verifiers'
  );
  assert.ok(
    pc.benchmarks.every((b) => b.dratTrimVerified && b.cppNativeDratVerified && b.cvc5ProofChecked),
    'Every benchmark must be independently verified by drat-trim, C++17 native verifier, and cvc5 --check-proofs'
  );
  assert.strictEqual(pc.threeBarriersAnalysis.length, 3);

  // 6. 7-Tier Originality Registry & 9/9 Manuscripts Audit with ZERO discrepancies
  assert.ok(res.originalityRegistry7Tier.length >= 7);
  assert.ok(res.countsBy7Tier.PROBLEMA_DESCHISA >= 1, 'Open problems must be explicitly registered');
  assert.ok(res.countsBy7Tier.TENTATIVA_ESUATA >= 1, 'Failed/retracted attempts must be explicitly registered');
  assert.strictEqual(res.manuscriptAuditAll9.manuscriptsAudited, 9, 'All 9 manuscripts (01..09) must be audited');
  assert.strictEqual(res.manuscriptAuditAll9.manuscriptsPassed, 9, 'All 9 manuscripts must pass adversarial audit');
  assert.strictEqual(res.manuscriptAuditAll9.totalDiscrepancies, 0, 'Zero manuscript discrepancies allowed');
  assert.strictEqual(res.manuscriptAuditAll9.allPassed, true);

  // 7. Artifacts on disk & OMXF v1 SHA-256 seal
  const omxfPath = path.join(archiveDir, 'xilon_open_exchange_v1.json');
  for (const p of [
    res.theoremRegistryPath,
    res.checkpointPath,
    res.failedAttemptsPath,
    res.manuscriptAuditPath,
    res.reportMdPath,
    res.reportJsonPath,
    omxfPath,
  ]) {
    assert.ok(fs.existsSync(p), `Expected artifact missing on disk: ${p}`);
  }
  const omxfDoc = JSON.parse(fs.readFileSync(omxfPath, 'utf-8'));
  const omxfCheck = validateOmxfDocument(omxfDoc);
  assert.strictEqual(omxfCheck.valid, true, `OMXF validation failed: ${omxfCheck.errors.join('; ')}`);

  console.log(
    `PASS: Etapa 8 verified (${aud.totalTheoremsAudited} Lean 4 theorems, 0 sorry, 0 custom axioms, 0 cycles, 42/42 Core42 triple-verified, 6/6 Proof Complexity benchmarks consistent, 9/9 manuscripts 0 discrepancies, OMXF SHA-256 valid).`
  );
}

runEtapa8Tests();
