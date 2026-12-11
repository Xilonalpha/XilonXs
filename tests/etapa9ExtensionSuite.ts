/**
 * XILONAI — ETAPA 9 EXTENSION ADVERSARIAL VERIFICATION SUITE (PARTS A–F)
 * Verifies every requirement of the independent audit extension:
 *   - PART A: All 42/42 Core42 solutions, all 55,296 mod 278460 rule certificates,
 *             exact BigInt + Python verification of 99.982205%, new infinite divisor families,
 *             and complete Z[k] Laurent / G*H=5Q^2 impossibility (0 counterexamples + Lean 4 Init).
 *   - PART B: Full Polynomial Calculus derivation trees + 100% standalone verifier + tamper rejection.
 *   - PART C: Cross-system transfer (Boolean vs rational LP separation, incomplete Lean rejection,
 *             SHA-256 over materialized objects, semantic checks for n > 8, symmetry reduction cert).
 *   - PART D: Proof complexity comparator (zero hardcoded conclusions, BSW natural log base e,
 *             forbid asymptotic extrapolation, measurement units, real execution tracking).
 *   - PART E: Autonomous lab & retry-enabled failure registry (budget/version/lemma retry triggers,
 *             standalone PC(F2) cache re-verification, epistemicProvenance separation).
 *   - PART F: Lean 4 individual `#print axioms` audit across all 6 files (zero sorryAx/custom axioms)
 *             and Etapa 9 vs Etapa 8 Diff Report generation.
 */

import fs from 'fs';
import path from 'path';
import type { DimacsCnf } from '../src/engine/cdclSolver';
import { generatePigeonholeCnf } from '../src/engine/combinatorialGenerators';
import {
  solveHybridAdaptive,
  solvePolynomialCalculusF2,
  solvePolynomialCalculusQ,
} from '../src/core/algebraicAndHybridEngine';
import {
  verifyPolynomialCalculusProofIndependently,
  type PolynomialCalculusProofCertificate,
} from '../src/core/pcProofVerifier';
import {
  transferCnfToLean4Verified,
  transferCnfToLinearQVerified,
  transferCnfToPolynomialIdealVerified,
  transferSymmetryReductionVerified,
} from '../src/core/crossSystemTransfer';
import {
  generateCliqueColoringCnf,
  runMultiSystemProofComplexityStudy,
} from '../src/core/proofComplexityComparator';
import {
  solveWithFailureAnalysisAndAdaptiveSwitching,
  TheoremDependencyGraph,
} from '../src/core/theoremDependencyAndAdaptiveLab';
import { runAutonomousResearchLab } from '../src/core/autonomousResearchLab';
import { runEtapa9ConsolidationCampaign } from '../src/core/etapa9ConsolidationCampaign';

interface CheckRecord {
  part: string;
  name: string;
  passed: boolean;
  detail: string;
}

const checks: CheckRecord[] = [];
function assertCheck(part: string, name: string, cond: boolean, detail: string): void {
  checks.push({ part, name, passed: cond, detail });
  if (!cond) {
    console.error(`[FAIL][${part}] ${name}: ${detail}`);
  }
}

async function main() {
  console.log('=== XILONAI ETAPA 9 EXTENSION SUITE (PARTS A–F) ===');

  // --------------------------------------------------------------------------
  // PART B: FULL POLYNOMIAL CALCULUS PROOF TREES & STANDALONE VERIFIER
  // --------------------------------------------------------------------------
  const tinyUnsat: DimacsCnf = {
    numVars: 3,
    clauses: [
      [1, 2],
      [-1, 2],
      [1, -2],
      [-1, -2],
    ],
    comments: ['4-clause exhaustive 2-var UNSAT'],
    parseWarnings: [],
  };
  const pcF2 = solvePolynomialCalculusF2(tinyUnsat, 3, 200);
  assertCheck(
    'PART_B_PC_VERIFIER',
    'PC(F2) derives 1=0 with full proof certificate verified by standalone verifier',
    pcF2.status === 'UNSAT' &&
      pcF2.derivesOne &&
      pcF2.verifiedIndependently &&
      Boolean(pcF2.proofCertificate) &&
      (pcF2.proofCertificate?.steps.length ?? 0) >= 5,
    `status=${pcF2.status}, verified=${pcF2.verifiedIndependently}, steps=${pcF2.proofCertificate?.steps.length}`
  );

  // Direct standalone verification & adversarial tamper rejection!
  if (pcF2.proofCertificate) {
    const directVer = verifyPolynomialCalculusProofIndependently(tinyUnsat, pcF2.proofCertificate);
    assertCheck(
      'PART_B_PC_VERIFIER',
      'Standalone pcProofVerifier accepts valid PC(F2) certificate',
      directVer.verified && directVer.derivesConstantOne && directVer.sha256Match,
      directVer.reason
    );

    // Tamper 1: corrupt final polynomial to 0 instead of 1
    const tampered1: PolynomialCalculusProofCertificate = JSON.parse(JSON.stringify(pcF2.proofCertificate));
    const lastStep = tampered1.steps[tampered1.steps.length - 1];
    if ('poly' in lastStep) lastStep.poly = [];
    const verTamper1 = verifyPolynomialCalculusProofIndependently(tinyUnsat, tampered1);
    assertCheck(
      'PART_B_PC_VERIFIER',
      'Standalone verifier REJECTS tampered final polynomial',
      !verTamper1.verified,
      verTamper1.reason
    );

    // Tamper 2: corrupt SHA-256 digest
    const tampered2: PolynomialCalculusProofCertificate = JSON.parse(JSON.stringify(pcF2.proofCertificate));
    tampered2.proofSha256 = '0'.repeat(64);
    const verTamper2 = verifyPolynomialCalculusProofIndependently(tinyUnsat, tampered2);
    assertCheck(
      'PART_B_PC_VERIFIER',
      'Standalone verifier REJECTS corrupted SHA-256 digest',
      !verTamper2.verified && !verTamper2.sha256Match,
      verTamper2.reason
    );

    // Tamper 3: test against a DIFFERENT CNF (must reject CLAUSE_AXIOM mismatch!)
    const otherCnf: DimacsCnf = {
      numVars: 3,
      clauses: [[1, 2], [-1, 2], [1, -2], [3]],
      comments: ['SAT CNF'],
      parseWarnings: [],
    };
    const verTamper3 = verifyPolynomialCalculusProofIndependently(otherCnf, pcF2.proofCertificate);
    assertCheck(
      'PART_B_PC_VERIFIER',
      'Standalone verifier REJECTS proof applied to mismatched SAT CNF',
      !verTamper3.verified,
      verTamper3.reason
    );
  }

  const pcQ = solvePolynomialCalculusQ(tinyUnsat, 3, 200);
  assertCheck(
    'PART_B_PC_VERIFIER',
    'PC(Q) derives 1=0 with exact BigInt rational proof verified independently',
    pcQ.status === 'UNSAT' && pcQ.derivesOne && pcQ.verifiedIndependently && Boolean(pcQ.proofCertificate),
    `status=${pcQ.status}, verified=${pcQ.verifiedIndependently}, steps=${pcQ.proofCertificate?.steps.length}`
  );

  const hybridRes = solveHybridAdaptive(tinyUnsat);
  assertCheck(
    'PART_B_PC_VERIFIER',
    'solveHybridAdaptive produces verified result (never unverified summary stub)',
    hybridRes.status === 'UNSAT' && hybridRes.verifiedIndependently,
    `strategy=${hybridRes.selectedStrategy}, verified=${hybridRes.verifiedIndependently}`
  );

  // --------------------------------------------------------------------------
  // PART C: CROSS-SYSTEM TRANSFER & FORMAL SYMMETRY REDUCTION CERTIFICATION
  // --------------------------------------------------------------------------
  const lpTransfer = transferCnfToLinearQVerified(tinyUnsat);
  assertCheck(
    'PART_C_CROSS_SYSTEM_TRANSFER',
    'CNF→LP explicitly separates Boolean {0,1}^n equivalence from rational [0,1]^n LP relaxation',
    lpTransfer.certificate.equivalenceScope === 'BOOLEAN_RESTRICTION_OF_RATIONAL_LP_RELAXATION' &&
      lpTransfer.certificate.rationalLpEquivalenceGuaranteed === false &&
      lpTransfer.relaxationAnalysis.isStrictRationalRelaxation === true &&
      lpTransfer.certificate.preservedEquivalence === true &&
      lpTransfer.certificate.targetHash.length === 64,
    `scope=${lpTransfer.certificate.equivalenceScope}, lpStatus=${lpTransfer.relaxationAnalysis.lpStatusOnRelaxation}`
  );

  // Large formula (n > 8) semantic verification for both LP and Polynomial Ideal!
  const php4 = generatePigeonholeCnf(4); // 20 vars > 8
  const lpLarge = transferCnfToLinearQVerified(php4);
  const polyLarge = transferCnfToPolynomialIdealVerified(php4, 'F2');
  assertCheck(
    'PART_C_CROSS_SYSTEM_TRANSFER',
    'Large formula (n=20 > 8) uses structural algebraic + 256-sample semantic verification (never blind true)',
    lpLarge.certificate.preservedEquivalence === true &&
      lpLarge.certificate.checks.some((c) => c.checkName.includes('256Sample') && c.passed) &&
      polyLarge.preservedEquivalence === true &&
      polyLarge.checks.some((c) => c.checkName.includes('Large_Formula_Semantic') && c.passed) &&
      polyLarge.targetArtifactPreview.includes('booleanAxioms'),
    `lpChecks=${lpLarge.certificate.checks.map((c) => c.checkName).join(',')}`
  );

  // Incomplete Lean 4 spec (PHP4 has 20 vars > Lean exhaustive threshold => proofComplete=false) MUST NEVER be certified as preservedEquivalence=true!
  const leanIncomplete = transferCnfToLean4Verified(php4, 'UNSAT', null, 'php4_incomplete');
  assertCheck(
    'PART_C_CROSS_SYSTEM_TRANSFER',
    'Incomplete Lean 4 transfer (proofComplete=false) strictly returns preservedEquivalence=false',
    leanIncomplete.proofComplete === false &&
      leanIncomplete.certificate.preservedEquivalence === false &&
      leanIncomplete.certificate.equivalenceScope === 'INCOMPLETE_SPECIFICATION_ONLY',
    `proofComplete=${leanIncomplete.proofComplete}, preserved=${leanIncomplete.certificate.preservedEquivalence}`
  );

  const leanComplete = transferCnfToLean4Verified(tinyUnsat, 'UNSAT', null, 'tiny_complete');
  assertCheck(
    'PART_C_CROSS_SYSTEM_TRANSFER',
    'Complete Lean 4 transfer (proofComplete=true, n<=8) compiles and verifies in Lean 4.14.0',
    leanComplete.proofComplete === true && leanComplete.certificate.preservedEquivalence === true,
    `proofComplete=${leanComplete.proofComplete}, preserved=${leanComplete.certificate.preservedEquivalence}`
  );

  // Formal symmetry reduction certification on a symmetric 4-variable cardinality CNF (true variable-swap automorphisms!)
  const symFormula: DimacsCnf = {
    numVars: 4,
    clauses: [
      [1, 2, 3, 4],
      [-1, -2],
      [-1, -3],
      [-1, -4],
      [-2, -3],
      [-2, -4],
      [-3, -4],
    ],
    comments: ['Symmetric exactly-one-of-4 formula (S_4 variable symmetry)'],
    parseWarnings: [],
  };
  const symCert = transferSymmetryReductionVerified(symFormula);
  const php3 = generatePigeonholeCnf(3);
  const symPhp3 = transferSymmetryReductionVerified(php3);
  assertCheck(
    'PART_C_CROSS_SYSTEM_TRANSFER',
    'Formal symmetry reduction independently verifies literal-swap automorphisms and lex-leader clauses',
    symCert.certificate.preservedEquivalence === true &&
      symCert.certificate.equivalenceScope === 'SYMMETRY_ORBIT_EQUISATISFIABILITY' &&
      symCert.certifiedSwaps.length === 2 &&
      symCert.symmetryBreakingClauses.length === 2 &&
      symPhp3.certificate.preservedEquivalence === true &&
      symCert.certificate.targetHash.length === 64,
    `symSwaps=${symCert.certifiedSwaps.length}, lexClauses=${symCert.symmetryBreakingClauses.length}, php3Preserved=${symPhp3.certificate.preservedEquivalence}`
  );

  // --------------------------------------------------------------------------
  // PART D: PROOF COMPLEXITY COMPARATOR (ZERO HARDCODING, BSW BASE e)
  // --------------------------------------------------------------------------
  const compReport = runMultiSystemProofComplexityStudy();
  const hasHardcodedOldNumbers =
    /1\.008|2\.298/.test(JSON.stringify(compReport.separationsObserved)) ||
    /1\.008|2\.298/.test(compReport.experimentalScopeCaveat);
  assertCheck(
    'PART_D_PROOF_COMPLEXITY_COMPARATOR',
    'Zero hardcoded prose constants (no 1.008 / 2.298), asymptotic extrapolation explicitly forbidden',
    !hasHardcodedOldNumbers &&
      compReport.asymptoticExtrapolationAllowed === false &&
      compReport.widthLengthObservations.every((w) => w.logBase === 'e') &&
      compReport.rows.length >= 6 &&
      compReport.measurementUnits.length >= 5,
    `rows=${compReport.rows.length}, units=${compReport.measurementUnits.length}`
  );

  // Verify BSW natural log formula on first width observation with proofLength > 0
  const bswObs = compReport.widthLengthObservations.find((w) => w.proofLength > 0);
  let bswExactOk = false;
  if (bswObs) {
    const gap = Math.max(1, bswObs.maxWidth - bswObs.initialWidthW0);
    const expected = Number(
      ((Math.log(bswObs.proofLength) * bswObs.numVars) / (gap * gap)).toFixed(4)
    );
    bswExactOk =
      bswObs.logBase === 'e' &&
      Math.abs(bswObs.bswNormalizedIndicator - expected) < 1e-6;
  }
  assertCheck(
    'PART_D_PROOF_COMPLEXITY_COMPARATOR',
    'BSW indicator uses natural logarithm base e: ln(S) * n / max(1, w_max - w_0)^2',
    bswExactOk,
    bswObs
      ? `family=${bswObs.family}(${bswObs.param}), bsw=${bswObs.bswNormalizedIndicator}, w0=${bswObs.initialWidthW0}, wmax=${bswObs.maxWidth}`
      : 'no width obs'
  );

  // --------------------------------------------------------------------------
  // PART E: AUTONOMOUS LAB, RETRY-ENABLED FAILURE REGISTRY & EPISTEMIC PROVENANCE
  // --------------------------------------------------------------------------
  const dag = new TheoremDependencyGraph();
  const k5 = generateCliqueColoringCnf(5);
  const k5Hash = solveWithFailureAnalysisAndAdaptiveSwitching(k5, dag, 1).problemHash;
  assertCheck(
    'PART_E_AUTONOMOUS_RETRY_AND_PROVENANCE',
    'Full 64-char SHA-256 problemHash in TheoremDependencyGraph',
    k5Hash.length === 64 && /^[0-9a-f]{64}$/.test(k5Hash),
    `hashLen=${k5Hash.length}`
  );

  // Test context-aware retry policy directly on Failure Registry:
  const testDag = new TheoremDependencyGraph();
  const fakeHash = 'a'.repeat(64);
  testDag.recordFailedSignature(
    fakeHash,
    'CDCL_RUP_BOUNDED',
    { budget: 10, algorithmVersion: 'v1', knownLemmasCount: 2 },
    'tight budget'
  );
  const skipSame = testDag.shouldSkipFailedStrategy(fakeHash, 'CDCL_RUP_BOUNDED', {
    budget: 10,
    algorithmVersion: 'v1',
    knownLemmasCount: 2,
  });
  const retryHigherBudget = testDag.shouldSkipFailedStrategy(fakeHash, 'CDCL_RUP_BOUNDED', {
    budget: 50,
    algorithmVersion: 'v1',
    knownLemmasCount: 2,
  });
  const retryNewAlg = testDag.shouldSkipFailedStrategy(fakeHash, 'CDCL_RUP_BOUNDED', {
    budget: 10,
    algorithmVersion: 'v2',
    knownLemmasCount: 2,
  });
  const retryNewLemmas = testDag.shouldSkipFailedStrategy(fakeHash, 'CDCL_RUP_BOUNDED', {
    budget: 10,
    algorithmVersion: 'v1',
    knownLemmasCount: 5,
  });
  assertCheck(
    'PART_E_AUTONOMOUS_RETRY_AND_PROVENANCE',
    'Failure registry skips identical conditions BUT automatically retries on higher budget / new algorithmVersion / new lemmas',
    skipSame.skip === true &&
      retryHigherBudget.skip === false &&
      Boolean(retryHigherBudget.retryReason) &&
      retryNewAlg.skip === false &&
      Boolean(retryNewAlg.retryReason) &&
      retryNewLemmas.skip === false &&
      Boolean(retryNewLemmas.retryReason),
    `same=${skipSame.skip}, budget=${retryHigherBudget.skip}, alg=${retryNewAlg.skip}, lemmas=${retryNewLemmas.skip}`
  );

  // Test standalone PC(F2) certificate cache re-verification in TheoremDependencyGraph!
  const pcCacheDag = new TheoremDependencyGraph();
  if (pcF2.proofCertificate) {
    const pcJson = JSON.stringify(pcF2.proofCertificate);
    const cryptoMod = await import('crypto');
    const tinyHash = solveWithFailureAnalysisAndAdaptiveSwitching(tinyUnsat, new TheoremDependencyGraph(), 100).problemHash;
    pcCacheDag.addNode({
      id: `thm_cnf_${tinyHash}`,
      kind: 'THEOREM',
      statement: 'Cached PC(F2) proof',
      domain: 'CNF_DIMACS',
      axiomsUsed: ['BooleanSemantics'],
      minimalHypotheses: [],
      verifiedBy: ['PC_F2_STANDALONE'],
      verified: true,
      structuredOutcome: 'UNSAT',
      certificateKind: 'PC_F2_IDEAL',
      certificatePayload: pcJson,
      certificateSha256: cryptoMod.createHash('sha256').update(pcJson, 'utf-8').digest('hex'),
    });
    const reused = solveWithFailureAnalysisAndAdaptiveSwitching(tinyUnsat, pcCacheDag, 100);
    assertCheck(
      'PART_E_AUTONOMOUS_RETRY_AND_PROVENANCE',
      'DAG cache reuses valid PC(F2) proof ONLY after standalone pcProofVerifier check',
      reused.reusedCachedLemmaOrResult === true && reused.cacheReverifiedIndependently === true,
      `reused=${reused.reusedCachedLemmaOrResult}, reverified=${reused.cacheReverifiedIndependently}`
    );
  }

  // Test epistemicProvenance separation + maxPhasesPerRun enforcement in runAutonomousResearchLab
  const labPartial = runAutonomousResearchLab({ resetCheckpoint: true, maxPhasesPerRun: 2 });
  const labComplete = runAutonomousResearchLab({ resetCheckpoint: false, maxPhasesPerRun: 10 });
  assertCheck(
    'PART_E_AUTONOMOUS_RETRY_AND_PROVENANCE',
    'maxPhasesPerRun enforced + explicit MANUAL_PRIOR_KNOWLEDGE vs AUTONOMOUS_DISCOVERY provenance',
    labPartial.completedAllPhases === false &&
      labPartial.executedPhasesThisRun.length === 2 &&
      labComplete.completedAllPhases === true &&
      labComplete.epistemicProvenance.manualPriorKnowledge.length >= 3 &&
      labComplete.epistemicProvenance.autonomousDiscoveries.length >= 2 &&
      labComplete.epistemicProvenance.autonomousCounterexampleRefutations.length >= 3,
    `partial=${labPartial.executedPhasesThisRun.length}, manual=${labComplete.epistemicProvenance.manualPriorKnowledge.length}, autoDisc=${labComplete.epistemicProvenance.autonomousDiscoveries.length}, autoRef=${labComplete.epistemicProvenance.autonomousCounterexampleRefutations.length}`
  );

  // --------------------------------------------------------------------------
  // PART A & F: RUN FULL ETAPA 9 EXTENDED CAMPAIGN & VERIFY ALL ARTIFACTS
  // --------------------------------------------------------------------------
  const campaign = runEtapa9ConsolidationCampaign();
  const s = campaign.sierpinskiCore42AndLaurentSummary;

  assertCheck(
    'PART_A_SIERPINSKI_CORE42_LAURENT',
    'ALL 42/42 Core42 individual solutions exported & triple-verified (BigInt + Z3 + cvc5)',
    s.core42Count === 42 &&
      s.all42VerifiedTriple === true &&
      fs.existsSync(path.resolve(process.cwd(), s.all42SolutionsFile)),
    `core42=${s.core42Count}, triple=${s.all42VerifiedTriple}`
  );

  assertCheck(
    'PART_A_SIERPINSKI_CORE42_LAURENT',
    'ALL 55,296 coprime classes mod 278460 certified (55,254 covered + 42 Core42)',
    s.totalCoprimeMod278460 === 55296 &&
      s.coveredMod278460 === 55254 &&
      s.core42Count === 42 &&
      fs.existsSync(path.resolve(process.cwd(), s.mod278460CertificatesFile)),
    `total=${s.totalCoprimeMod278460}, covered=${s.coveredMod278460}, core42=${s.core42Count}`
  );

  assertCheck(
    'PART_A_SIERPINSKI_CORE42_LAURENT',
    'Extended lifted density 99.982205% (= 684166229/684288000) independently verified via BigInt + Python',
    s.liftedDensityMatches99_982205 === true &&
      s.liftedCoveragePercent6dp === 99.982205 &&
      s.liftedCoverageExactFraction === '684166229/684288000',
    `pct=${s.liftedCoveragePercent6dp}, frac=${s.liftedCoverageExactFraction}`
  );

  assertCheck(
    'PART_A_SIERPINSKI_CORE42_LAURENT',
    'New infinite parametric divisor families discovered & strictly separated from individual witnesses',
    s.infiniteFamiliesDiscoveredCount >= 8 && s.unionCore42SmallestPrimesCovered >= 25,
    `families=${s.infiniteFamiliesDiscoveredCount}, unionHit=${s.unionCore42SmallestPrimesCovered}/42`
  );

  const laurentFile = JSON.parse(
    fs.readFileSync(path.resolve(process.cwd(), s.laurentReportFile), 'utf-8')
  );
  const cx = laurentFile.laurentAndCompleteZPolyAnalysis.counterexampleSearchesExecuted;
  assertCheck(
    'PART_A_SIERPINSKI_CORE42_LAURENT',
    'Complete Z[k] Laurent / divisor-pairing counterexample searches found 0 counterexamples',
    cx.divisorPairingCounterexamplesFound === 0 &&
      cx.type2CounterexamplesFound === 0 &&
      cx.type1CounterexamplesFound === 0 &&
      cx.zeroConstantTermCounterexamplesFound === 0,
    JSON.stringify(cx)
  );

  assertCheck(
    'PART_F_LEAN_AND_DIFF_REPORT',
    'All Lean 4 files compile cleanly, 0 sorryAx, 0 custom axioms, 57 central theorems (including complete Z[k] proof)',
    campaign.leanIndividualAxiomsSummary.allFilesCompiledCleanly &&
      campaign.leanIndividualAxiomsSummary.totalSorryAxFound === 0 &&
      campaign.leanIndividualAxiomsSummary.totalCustomAxiomsFound === 0 &&
      campaign.leanIndividualAxiomsSummary.allIndividualAxiomChecksStandardOnly &&
      campaign.leanIndividualAxiomsSummary.centralTheoremsCount === 57,
    `total=${campaign.leanIndividualAxiomsSummary.totalPublicTheorems}, central=${campaign.leanIndividualAxiomsSummary.centralTheoremsCount}, sorry=${campaign.leanIndividualAxiomsSummary.totalSorryAxFound}`
  );

  assertCheck(
    'PART_F_LEAN_AND_DIFF_REPORT',
    'Honest classification BINGO INTERMEDIAR, 0 manuscript discrepancies, valid OMXF, and Etapa 9 vs Etapa 8 Diff Report generated',
    campaign.classification === 'BINGO INTERMEDIAR' &&
      campaign.bingoMondialClaimed === false &&
      campaign.manuscriptAuditSummary.totalDiscrepancies === 0 &&
      campaign.omxfIntegrity.valid === true &&
      fs.existsSync(path.resolve(process.cwd(), campaign.etapa9VsEtapa8DiffFiles.markdown)) &&
      fs.existsSync(path.resolve(process.cwd(), campaign.etapa9VsEtapa8DiffFiles.json)),
    `class=${campaign.classification}, manuscripts=${campaign.manuscriptAuditSummary.passedManuscripts}/${campaign.manuscriptAuditSummary.totalManuscriptsAudited}, omxf=${campaign.omxfIntegrity.valid}`
  );

  const passed = checks.filter((c) => c.passed).length;
  const failed = checks.length - passed;
  const summary = {
    generatedAt: new Date().toISOString(),
    totalChecks: checks.length,
    passedChecks: passed,
    failedChecks: failed,
    allPassed: failed === 0,
    checks,
  };
  fs.writeFileSync(
    path.resolve(process.cwd(), 'research_archive', 'etapa9_extension_test_results.json'),
    JSON.stringify(summary, null, 2),
    'utf-8'
  );

  console.log(`\n=== SUMMARY: ${passed}/${checks.length} PASSED (failed=${failed}) ===`);
  if (failed > 0) {
    process.exit(1);
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
