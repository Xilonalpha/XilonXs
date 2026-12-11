/**
 * XILONAI — ETAPA 9 PERMANENT CRITICAL KERNEL ADVERSARIAL REGRESSION SUITE
 */

import fs from 'fs';
import path from 'path';
import {
  trustedVerifyParametricProof,
  trustedVerifyIncrementalProofTree,
  trustedVerifyAdditionChainBigInt,
  parseStrictBigInt,
  parseStrictRupLine,
} from '../src/core/trustedKernelChecker';
import {
  proveSymbolicMersenneLiftingParametric,
  proveSymbolicSparsePowerFamily,
  verifyMersenneStarTelescopingRegressionOn123,
  discoverSymbolicCarryAndChainInvariants,
} from '../src/core/symbolicParametricProver';
import {
  analyzeAdditionChain,
  checkIsHansenChain,
  findCertifiedOptimalAdditionChain,
} from '../src/core/additionChainEngine';
import {
  sealOmxfDocument,
  validateOmxfDocument,
  importAndReverifyOmxfDocument,
  type OpenMathematicalExchangeDocument,
} from '../src/core/universalOpenExchangeFormat';
import {
  deriveEpistemicStatus,
  promoteEpistemicStatus,
  isEpistemicallyVerified,
  type EpistemicStatus,
} from '../src/core/epistemicStatus';
import { createIncrementalSession, stepIncrementalSession } from '../src/core/incrementalProver';
import { verifyPolynomialCalculusProofIndependently } from '../src/core/pcProofVerifier';
import { solvePolynomialCalculusF2 } from '../src/core/algebraicAndHybridEngine';
import { verifyDratCertificate } from '../src/core/dratLratEngine';
import { generatePigeonholeCnf } from '../src/engine/combinatorialGenerators';
import { solveAndVerifyExternalSat, verifyWithZ3, verifyWithCvc5 } from '../src/core/externalVerifiers';
import { runLaurentAndCompleteZPolyAnalysis } from '../src/core/sierpinskiCore42AndLaurentResearch';
import { buildVerifiedBibliographyEtapa9 } from '../src/core/etapa9ConsolidationCampaign';
import type { IncrementalProofTree } from '../src/core/types';

interface CheckResult {
  id: string;
  section: string;
  description: string;
  passed: boolean;
  details: string;
}

const checks: CheckResult[] = [];

function record(section: string, id: string, description: string, passed: boolean, details: string): void {
  checks.push({ id, section, description, passed, details });
  const icon = passed ? 'PASS' : 'FAIL';
  console.log(`  [${icon}] ${id}: ${description} — ${details}`);
}

function mustThrow(fn: () => unknown): { threw: boolean; message: string } {
  try {
    fn();
    return { threw: false, message: 'did NOT throw' };
  } catch (err) {
    return { threw: true, message: err instanceof Error ? err.message : String(err) };
  }
}

async function main(): Promise<void> {
  console.log('=== XILONAI ETAPA 9 — CRITICAL KERNEL ADVERSARIAL REGRESSION SUITE ===\n');

  // --------------------------------------------------------------------------
  // SECTION 1: TRUSTED KERNEL TCB (`trustedKernelChecker.ts`)
  // --------------------------------------------------------------------------
  console.log('[SECTION 1] Trusted Kernel TCB Adversarial Attacks');

  // 1.1 Fake 1=2 parametric certificate MUST be rejected
  const fake1Eq2Cert = {
    id: 'FAKE_1_EQ_2',
    familyName: '1 = 2',
    symbolicStatement: '1 = 2',
    parameters: ['k'],
    closedFormBound: '1 = 2',
    symbolicSteps: [
      {
        step: 1,
        rule: 'FAKE',
        symbolicExpression: '1 = 2',
        justification: 'Forged claim',
        holds: true,
      },
    ],
    finiteSpecializations: [{ params: { k: 1 }, exactValues: { lhs: '1', rhs: '2' }, holds: true }],
    provenUniversallyInLean4: true,
  };
  const r1_1 = trustedVerifyParametricProof(fake1Eq2Cert);
  record(
    'SECTION_1_TCB_KERNEL',
    'TCB_01_REJECT_FAKE_1_EQ_2',
    'Rejects forged parametric certificate claiming 1 = 2',
    r1_1.status === 'INVALID' && !r1_1.valid,
    `status=${r1_1.status}, failed=${r1_1.failedChecks.length}`
  );

  // 1.2 Genuine Mersenne & Sparse Power parametric certificates MUST pass
  const genuineMersenne = proveSymbolicMersenneLiftingParametric('2^k - 1', [2, 3, 4]);
  const r1_2a = trustedVerifyParametricProof(genuineMersenne);
  record(
    'SECTION_1_TCB_KERNEL',
    'TCB_02_ACCEPT_GENUINE_MERSENNE_CERT',
    'Accepts genuine Mersenne parametric certificate via AST + Lean check',
    r1_2a.status === 'VALID' && r1_2a.valid,
    `status=${r1_2a.status}, passedChecks=${r1_2a.passedChecks.length}`
  );

  const genuineSparse = proveSymbolicSparsePowerFamily([
    { a: 6, b: 2 },
    { a: 10, b: 3 },
  ]);
  const r1_2b = trustedVerifyParametricProof(genuineSparse);
  record(
    'SECTION_1_TCB_KERNEL',
    'TCB_03_ACCEPT_GENUINE_SPARSE_CERT',
    'Accepts genuine sparse 2^a + 2^b parametric certificate',
    r1_2b.status === 'VALID' && r1_2b.valid,
    `status=${r1_2b.status}, passedChecks=${r1_2b.passedChecks.length}`
  );

  // 1.3 Tampered SHA-256 / mutated closedFormBound on genuine cert MUST be rejected
  const tamperedMersenne = {
    ...genuineMersenne,
    closedFormBound: '1 = 2',
  };
  const r1_3 = trustedVerifyParametricProof(tamperedMersenne);
  record(
    'SECTION_1_TCB_KERNEL',
    'TCB_04_REJECT_TAMPERED_PARAMETRIC_CERT',
    'Rejects tampered closedFormBound / SHA-256 on parametric cert',
    r1_3.status === 'INVALID' && !r1_3.valid,
    `status=${r1_3.status}, firstErr=${r1_3.failedChecks[0] ?? 'none'}`
  );

  // 1.4 Genuine incremental UNSAT proof tree on PHP(3,2) MUST pass
  const php32 = generatePigeonholeCnf(2);
  let genuineTree = createIncrementalSession(php32, `adv_php32_${Date.now()}`);
  for (let i = 0; i < 10 && genuineTree.status === 'IN_PROGRESS'; i++) {
    genuineTree = stepIncrementalSession(php32, genuineTree, {
      maxNodesToProcess: 8,
      conflictBudgetPerNode: 5,
    });
  }
  const r1_4 = trustedVerifyIncrementalProofTree(php32, genuineTree);
  record(
    'SECTION_1_TCB_KERNEL',
    'TCB_05_ACCEPT_GENUINE_UNSAT_TREE',
    'Accepts genuine PHP(3,2) incremental proof tree via full local RUP check',
    genuineTree.status === 'UNSAT' && r1_4.status === 'VALID' && r1_4.valid,
    `treeStatus=${genuineTree.status}, tcbStatus=${r1_4.status}`
  );

  // 1.5 Forged CERTIFIED_UNSAT leaf (valid trailing "0", invalid local RUP) MUST be rejected
  const satisfiableCnf = {
    numVars: 2,
    clauses: [
      [1, 2],
      [-1, 2],
    ],
    comments: [] as string[],
  };
  const makeBaseTree = (overrides: Partial<IncrementalProofTree>): IncrementalProofTree => ({
    sessionId: 'adv_synthetic',
    problemHash: 'synthetic_hash',
    numVars: satisfiableCnf.numVars,
    numBaseClauses: satisfiableCnf.clauses.length,
    status: 'UNSAT',
    model: null,
    totalConflicts: 1,
    reusedCertifiedBranches: 0,
    rootId: 'n0',
    openQueue: [],
    globalLearnedClauses: [],
    globalRupSteps: [],
    updatedAt: new Date().toISOString(),
    nodes: {
      n0: {
        nodeId: 'n0',
        parentId: null,
        decisionLiteral: null,
        decisionLevel: 0,
        status: 'CERTIFIED_UNSAT',
        learnedClausesCount: 1,
        rupSteps: ['1 0', '0'],
        childrenIds: [],
      },
    },
    ...overrides,
  });

  const forgedLeafTree = makeBaseTree({});
  const r1_5 = trustedVerifyIncrementalProofTree(satisfiableCnf, forgedLeafTree);
  record(
    'SECTION_1_TCB_KERNEL',
    'TCB_06_REJECT_FORGED_CERTIFIED_UNSAT_LEAF',
    'Rejects forged CERTIFIED_UNSAT leaf with invalid local RUP despite trailing "0"',
    r1_5.status === 'INVALID' && !r1_5.valid,
    `status=${r1_5.status}, err=${r1_5.failedChecks[0] ?? 'none'}`
  );

  // 1.6 SAT tree WITHOUT witness OR with FALSIFYING witness MUST be rejected
  const satNoWitnessTree = makeBaseTree({
    status: 'SAT',
    model: null,
    nodes: {
      n0: {
        nodeId: 'n0',
        parentId: null,
        decisionLiteral: null,
        decisionLevel: 0,
        status: 'SAT_FOUND',
        learnedClausesCount: 0,
        rupSteps: [],
        childrenIds: [],
      },
    },
  });
  const r1_6a = trustedVerifyIncrementalProofTree(satisfiableCnf, satNoWitnessTree);
  record(
    'SECTION_1_TCB_KERNEL',
    'TCB_07_REJECT_SAT_WITHOUT_WITNESS',
    'Rejects SAT tree missing verifiable assignment model',
    r1_6a.status === 'INVALID' && !r1_6a.valid,
    `status=${r1_6a.status}`
  );

  const satBadWitnessTree: IncrementalProofTree = {
    ...satNoWitnessTree,
    model: [1, -2],
  };
  const r1_6b = trustedVerifyIncrementalProofTree(satisfiableCnf, satBadWitnessTree);
  record(
    'SECTION_1_TCB_KERNEL',
    'TCB_08_REJECT_SAT_WITH_FALSIFYING_WITNESS',
    'Rejects SAT tree whose model falsifies a clause',
    r1_6b.status === 'INVALID' && !r1_6b.valid,
    `status=${r1_6b.status}`
  );

  const satValidWitnessTree: IncrementalProofTree = {
    ...satNoWitnessTree,
    model: [1, 2],
  };
  const r1_6c = trustedVerifyIncrementalProofTree(satisfiableCnf, satValidWitnessTree);
  record(
    'SECTION_1_TCB_KERNEL',
    'TCB_09_ACCEPT_SAT_WITH_VERIFIED_WITNESS',
    'Accepts SAT tree with verified satisfying assignment',
    r1_6c.status === 'VALID' && r1_6c.valid,
    `status=${r1_6c.status}`
  );

  // 1.7 Literal 0 / -0 in branching MUST be rejected
  const zeroBranchTree = makeBaseTree({
    nodes: {
      n0: {
        nodeId: 'n0',
        parentId: null,
        decisionLiteral: null,
        decisionLevel: 0,
        status: 'CERTIFIED_UNSAT',
        learnedClausesCount: 0,
        rupSteps: [],
        childrenIds: ['n1', 'n2'],
      },
      n1: {
        nodeId: 'n1',
        parentId: 'n0',
        decisionLiteral: 0,
        decisionLevel: 1,
        status: 'CERTIFIED_UNSAT',
        learnedClausesCount: 0,
        rupSteps: ['0'],
        childrenIds: [],
      },
      n2: {
        nodeId: 'n2',
        parentId: 'n0',
        decisionLiteral: -0,
        decisionLevel: 1,
        status: 'CERTIFIED_UNSAT',
        learnedClausesCount: 0,
        rupSteps: ['0'],
        childrenIds: [],
      },
    },
  });
  const r1_7 = trustedVerifyIncrementalProofTree(satisfiableCnf, zeroBranchTree);
  record(
    'SECTION_1_TCB_KERNEL',
    'TCB_10_REJECT_ZERO_BRANCH_LITERAL',
    'Rejects literal 0 / -0 in incremental tree branching',
    r1_7.status === 'INVALID' && !r1_7.valid,
    `status=${r1_7.status}`
  );

  // 1.8 Blank line treated as empty clause, missing trailing 0, non-canonical tokens MUST be rejected
  const pBlank = parseStrictRupLine('', 5);
  const pMissingZero = parseStrictRupLine('1 2', 5);
  const pNegZero = parseStrictRupLine('1 -0', 5);
  const pDoubleZero = parseStrictRupLine('00', 5);
  const pValidEmpty = parseStrictRupLine('0', 5);
  record(
    'SECTION_1_TCB_KERNEL',
    'TCB_11_STRICT_RUP_SYNTAX_REJECTIONS',
    'Rejects blank line, missing 0, -0, 00 and accepts canonical "0"',
    !pBlank.ok && !pMissingZero.ok && !pNegZero.ok && !pDoubleZero.ok && pValidEmpty.ok && pValidEmpty.lits.length === 0,
    `blank=${pBlank.ok}, noZero=${pMissingZero.ok}, neg0=${pNegZero.ok}, 00=${pDoubleZero.ok}, valid0=${pValidEmpty.ok}`
  );

  // 1.9 Invalid BigInt strings MUST return INVALID without throwing
  const badBigInputs: unknown[] = ['abc', '1.5', '', '-0', '00', '12n', null, undefined, ' 42 '];
  let threwOnBadBig = false;
  let allRejectedBig = true;
  try {
    for (const bad of badBigInputs) {
      const parsed = parseStrictBigInt(bad);
      if (parsed.ok) allRejectedBig = false;
    }
    const badChainRes = trustedVerifyAdditionChainBigInt(['1', 'not_a_bigint']);
    if (badChainRes.status !== 'INVALID') allRejectedBig = false;
  } catch {
    threwOnBadBig = true;
  }
  record(
    'SECTION_1_TCB_KERNEL',
    'TCB_12_SAFE_BIGINT_NO_UNHANDLED_THROW',
    'Rejects all malformed BigInt strings with status=INVALID and zero unhandled exceptions',
    !threwOnBadBig && allRejectedBig,
    `threw=${threwOnBadBig}, allRejected=${allRejectedBig}`
  );

  // 1.10 IN_PROGRESS tree MUST return UNKNOWN
  const inProgressTree = makeBaseTree({
    status: 'IN_PROGRESS',
    openQueue: ['n0'],
    nodes: {
      n0: {
        nodeId: 'n0',
        parentId: null,
        decisionLiteral: null,
        decisionLevel: 0,
        status: 'OPEN',
        learnedClausesCount: 0,
        rupSteps: [],
        childrenIds: [],
      },
    },
  });
  const r1_10 = trustedVerifyIncrementalProofTree(satisfiableCnf, inProgressTree);
  record(
    'SECTION_1_TCB_KERNEL',
    'TCB_13_UNKNOWN_ON_IN_PROGRESS_TREE',
    'Returns explicit UNKNOWN for incomplete / IN_PROGRESS proof tree',
    r1_10.status === 'UNKNOWN' && !r1_10.valid,
    `status=${r1_10.status}`
  );

  // --------------------------------------------------------------------------
  // SECTION 2: SYMBOLIC PARAMETRIC PROVER (`symbolicParametricProver.ts`)
  // --------------------------------------------------------------------------
  console.log('\n[SECTION 2] Symbolic Parametric Prover Adversarial Attacks');

  const tEmptyMersenne = mustThrow(() => proveSymbolicMersenneLiftingParametric('2^k - 1', []));
  const tEmptySparse = mustThrow(() => proveSymbolicSparsePowerFamily([]));
  record(
    'SECTION_2_SYMBOLIC_PROVER',
    'SYM_01_REJECT_VACUOUS_EMPTY_ARRAYS',
    'Rejects empty arrays instead of vacuous Array.every() === true',
    tEmptyMersenne.threw && tEmptySparse.threw,
    `mersenneThrew=${tEmptyMersenne.threw}, sparseThrew=${tEmptySparse.threw}`
  );

  const tBadK0 = mustThrow(() => proveSymbolicMersenneLiftingParametric('2^k - 1', [0]));
  const tBadKNeg = mustThrow(() => proveSymbolicMersenneLiftingParametric('2^k - 1', [-2]));
  const tBadSparseDomain = mustThrow(() => proveSymbolicSparsePowerFamily([{ a: 3, b: 3 }]));
  const tBadSparseB0 = mustThrow(() => proveSymbolicSparsePowerFamily([{ a: 3, b: 0 }]));
  record(
    'SECTION_2_SYMBOLIC_PROVER',
    'SYM_02_REJECT_OUT_OF_DOMAIN_PARAMS',
    'Rejects out-of-domain parameters (k=0, k=-2, a<=b, b=0)',
    tBadK0.threw && tBadKNeg.threw && tBadSparseDomain.threw && tBadSparseB0.threw,
    `k0=${tBadK0.threw}, kNeg=${tBadKNeg.threw}, a<=b=${tBadSparseDomain.threw}, b=0=${tBadSparseB0.threw}`
  );

  const tMutatedSchema = mustThrow(() => proveSymbolicMersenneLiftingParametric('1 = 2', [2, 3]));
  record(
    'SECTION_2_SYMBOLIC_PROVER',
    'SYM_03_REJECT_MUTATED_FAMILY_IDENTITY',
    'Rejects arbitrary mutation of parametric schemaName ("1 = 2")',
    tMutatedSchema.threw,
    `threw=${tMutatedSchema.threw}, msg=${tMutatedSchema.message.slice(0, 70)}`
  );

  const mersenne123 = verifyMersenneStarTelescopingRegressionOn123();
  const invBundle = discoverSymbolicCarryAndChainInvariants();
  record(
    'SECTION_2_SYMBOLIC_PROVER',
    'SYM_04_MERSENNE_CARRY_REGRESSION_123',
    'Mersenne telescoping on optimal chain [1,2,3]: non-doubling carries (1-0=1) holds while buggy total carries (1-1=0) fails',
    mersenne123.correctedFormulaHolds &&
      !mersenne123.buggyTotalCarriesFormulaHolds &&
      mersenne123.doublingCarries === 1 &&
      mersenne123.nonDoublingCarries === 0 &&
      invBundle.mersenneRegressionOn123.correctedFormulaHolds,
    `corrected=${mersenne123.correctedFormulaHolds}, buggy=${mersenne123.buggyTotalCarriesFormulaHolds}, dCarries=${mersenne123.doublingCarries}, ndCarries=${mersenne123.nonDoublingCarries}`
  );

  record(
    'SECTION_2_SYMBOLIC_PROVER',
    'SYM_05_NO_HARDCODED_UNIVERSAL_WITHOUT_LEAN',
    'Verified auxiliary Lean rules do not certify the full parametric theorem',
    genuineMersenne.lean4UniversalRulesVerified === true &&
      genuineMersenne.epistemicStatus === 'PROOF_CANDIDATE' &&
      genuineMersenne.finiteChecksOnly === true &&
      genuineMersenne.verifiedByRules === false,
    `epistemic=${genuineMersenne.epistemicStatus}, leanLive=${genuineMersenne.lean4UniversalRulesVerified}`
  );

  // --------------------------------------------------------------------------
  // SECTION 3: ADDITION CHAIN ENGINE (`additionChainEngine.ts`)
  // --------------------------------------------------------------------------
  console.log('\n[SECTION 3] Addition Chain Engine Mathematical Precision Audit');

  const chain1235 = analyzeAdditionChain([1n, 2n, 3n, 5n]);
  record(
    'SECTION_3_ADDITION_CHAINS',
    'AC_01_SMALL_STEPS_NEQ_NON_DOUBLINGS_1235',
    'On [1,2,3,5], smallStepsCount (1) is strictly separated from nonDoublingCount (2) and bigNonDoublingStepsCount (1)',
    chain1235.valid &&
      chain1235.smallStepsCount === 1 &&
      chain1235.nonDoublingCount === 2 &&
      chain1235.bigStepsCount === 2 &&
      chain1235.bigNonDoublingStepsCount === 1 &&
      chain1235.optimalityProved === false,
    `small=${chain1235.smallStepsCount}, nonDoub=${chain1235.nonDoublingCount}, bigNonDoub=${chain1235.bigNonDoublingStepsCount}, optProved=${chain1235.optimalityProved}`
  );

  const chain12347 = analyzeAdditionChain([1n, 2n, 3n, 4n, 7n]);
  record(
    'SECTION_3_ADDITION_CHAINS',
    'AC_02_EXACT_HANSEN_NON_STAR_12347',
    'Correctly identifies [1,2,3,4,7] as Hansen (true) AND non-star (false)',
    chain12347.valid &&
      chain12347.isStarChain === false &&
      chain12347.isHansenChain === true &&
      checkIsHansenChain([1n, 2n, 3n, 4n, 7n]) === true,
    `isStar=${chain12347.isStarChain}, isHansen=${chain12347.isHansenChain}`
  );

  const opt15 = findCertifiedOptimalAdditionChain(15n, 200_000);
  const optBudgetExceeded = findCertifiedOptimalAdditionChain(191n, 50);
  record(
    'SECTION_3_ADDITION_CHAINS',
    'AC_03_CERTIFIED_OPTIMAL_IDA_STAR_AND_UNKNOWN_BUDGET',
    'Certifies l(15)=5 exhaustively (OPTIMAL_CERTIFIED) and returns UNKNOWN when search budget is exhausted',
    opt15.status === 'OPTIMAL_CERTIFIED' &&
      opt15.optimalLength === 5 &&
      opt15.epistemicStatus === 'INTERNALLY_VERIFIED' &&
      optBudgetExceeded.status === 'UNKNOWN' &&
      optBudgetExceeded.epistemicStatus === 'UNKNOWN',
    `opt15=${opt15.status}(len=${opt15.optimalLength}), tinyBudget=${optBudgetExceeded.status}`
  );

  // --------------------------------------------------------------------------
  // SECTION 4: OMXF EXCHANGE FORMAT (`universalOpenExchangeFormat.ts`)
  // --------------------------------------------------------------------------
  console.log('\n[SECTION 4] OMXF Exchange Format Validation & Crypto vs Math Separation');

  const validBaseDoc: Omit<OpenMathematicalExchangeDocument, 'integritySha256'> = {
    format: 'xilon-omxf/v1',
    schemaUri: 'urn:xilonai:omxf:v1',
    generatedAt: new Date().toISOString(),
    standalone: true,
    theorems: [
      {
        id: 'THM_TEST_1',
        kind: 'THEOREM',
        statement: 'Test theorem with verifiedBy evidence',
        domain: 'TEST',
        axiomsUsed: ['Lean4.Init'],
        minimalHypotheses: [],
        verifiedBy: ['lean 4.14.0'],
        verified: true,
        epistemicStatus: 'FORMALLY_VERIFIED',
      },
    ],
    conjectures: [],
    lemmas: [],
    certificates: [
      {
        id: 'CERT_TEST_1',
        type: 'LEAN4',
        title: 'Test Lean cert',
        content: 'theorem t : True := trivial',
        sha256: 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
        verified: true,
        verifier: 'lean 4.14.0',
      },
    ],
    dependencyGraph: { nodes: ['THM_TEST_1'], edges: [] },
    theoremDependencyEdges: [],
    graphs: [],
    searchTrees: [],
    algorithms: [],
    counterexamples: [],
    partialProofs: [],
    checkpoints: [],
  };
  const sealedValid = sealOmxfDocument(validBaseDoc);
  const valValid = validateOmxfDocument(sealedValid);
  record(
    'SECTION_4_OMXF_HARDENING',
    'OMXF_01_SEPARATE_CRYPTO_FROM_MATH_TRUTH',
    'Sealed OMXF doc has cryptographicIntegrityValid=true AND mathematicallyVerified=false until re-verified',
    valValid.valid === true &&
      valValid.cryptographicIntegrityValid === true &&
      valValid.mathematicallyVerified === false,
    `valid=${valValid.valid}, crypto=${valValid.cryptographicIntegrityValid}, mathVerified=${valValid.mathematicallyVerified}`
  );

  const reverifyBadCert = importAndReverifyOmxfDocument(sealedValid);
  record(
    'SECTION_4_OMXF_HARDENING',
    'OMXF_02_REVERIFY_CATCHES_CORRUPTED_INNER_CERT',
    'importAndReverifyOmxfDocument rejects sealed OMXF doc whose inner certificate SHA-256 is forged',
    reverifyBadCert.cryptographicIntegrityValid === true &&
      reverifyBadCert.mathematicallyVerified === false &&
      reverifyBadCert.reverifiedCertificatesFailed >= 1,
    `crypto=${reverifyBadCert.cryptographicIntegrityValid}, math=${reverifyBadCert.mathematicallyVerified}, failedCerts=${reverifyBadCert.reverifiedCertificatesFailed}`
  );

  const badNullTheorem = sealOmxfDocument({ ...validBaseDoc, theorems: [null as never] });
  const badSchemaUri = sealOmxfDocument({ ...validBaseDoc, schemaUri: 'urn:evil:v99' as never });
  const badDate = sealOmxfDocument({ ...validBaseDoc, generatedAt: 'not-a-date' });
  const badEmptyCert = sealOmxfDocument({
    ...validBaseDoc,
    certificates: [{ ...validBaseDoc.certificates[0], content: '   ' }],
  });
  const badUnbackedVerified = sealOmxfDocument({
    ...validBaseDoc,
    theorems: [{ ...validBaseDoc.theorems[0], verified: true, verifiedBy: [] }],
  });

  const omxfRejects = [
    validateOmxfDocument(badNullTheorem).valid === false,
    validateOmxfDocument(badSchemaUri).valid === false,
    validateOmxfDocument(badDate).valid === false,
    validateOmxfDocument(badEmptyCert).valid === false,
    validateOmxfDocument(badUnbackedVerified).valid === false,
  ];
  record(
    'SECTION_4_OMXF_HARDENING',
    'OMXF_03_REJECT_ALL_MALFORMED_DOCS',
    'Rejects null theorems, incompatible schemaUri, invalid ISO date, empty certificate, and unbacked verified:true',
    omxfRejects.every(Boolean),
    `rejections=[${omxfRejects.join(', ')}]`
  );

  // --------------------------------------------------------------------------
  // SECTION 5: 8-STATE EPISTEMIC STATE MACHINE (`epistemicStatus.ts`)
  // --------------------------------------------------------------------------
  console.log('\n[SECTION 5] 8-State Epistemic State Machine');

  const all8States: EpistemicStatus[] = [
    deriveEpistemicStatus({}),
    deriveEpistemicStatus({ finiteSamplesTested: 50, counterexamplesFound: 0 }),
    deriveEpistemicStatus({ hasStructuredProofArtifact: true }),
    deriveEpistemicStatus({ internalVerifierExecuted: true, internalVerifierPassed: true }),
    deriveEpistemicStatus({ externalVerifiersExecuted: ['drat-trim'], externalVerifiersPassed: true }),
    deriveEpistemicStatus({
      lean4CompiledCleanly: true,
      lean4ZeroSorryAndStandardAxioms: true,
      lean4TheoremRef: 'XilonaiRules.resolution_rule_sound',
    }),
    deriveEpistemicStatus({ counterexamplesFound: 1 }),
    deriveEpistemicStatus({ verificationIncompleteOrBudgetExceeded: true }),
  ];
  const expected8: EpistemicStatus[] = [
    'CONJECTURE',
    'EXPERIMENTALLY_SUPPORTED',
    'PROOF_CANDIDATE',
    'INTERNALLY_VERIFIED',
    'EXTERNALLY_VERIFIED',
    'FORMALLY_VERIFIED',
    'INVALID',
    'UNKNOWN',
  ];
  const unauthorizedPromo = promoteEpistemicStatus('EXPERIMENTALLY_SUPPORTED', 'FORMALLY_VERIFIED', {
    finiteSamplesTested: 1000,
    counterexamplesFound: 0,
  });
  const counterexampleOverride = promoteEpistemicStatus('PROOF_CANDIDATE', 'EXTERNALLY_VERIFIED', {
    counterexamplesFound: 1,
    externalVerifiersExecuted: ['z3'],
    externalVerifiersPassed: true,
  });

  record(
    'SECTION_5_EPISTEMIC_STATE_MACHINE',
    'EPI_01_ALL_8_STATES_AND_PROMOTION_GUARD',
    'All 8 epistemic states derive cleanly; unauthorized promotion is blocked; counterexample forces INVALID',
    JSON.stringify(all8States) === JSON.stringify(expected8) &&
      unauthorizedPromo.allowed === false &&
      unauthorizedPromo.resultingStatus === 'EXPERIMENTALLY_SUPPORTED' &&
      counterexampleOverride.allowed === false &&
      counterexampleOverride.resultingStatus === 'INVALID' &&
      !isEpistemicallyVerified('EXPERIMENTALLY_SUPPORTED') &&
      isEpistemicallyVerified('FORMALLY_VERIFIED'),
    `statesOk=${JSON.stringify(all8States) === JSON.stringify(expected8)}, unauthBlocked=${!unauthorizedPromo.allowed}, cxForcedInvalid=${counterexampleOverride.resultingStatus === 'INVALID'}`
  );

  // --------------------------------------------------------------------------
  // SECTION 6: SIERPINSKI SCHINZEL (2000) RE-EVALUATION & RATIONAL POLY ANALYSIS
  // --------------------------------------------------------------------------
  console.log('\n[SECTION 6] Sierpiński Schinzel (2000) Re-evaluation & Rational Polynomial Analysis');

  const laurent = runLaurentAndCompleteZPolyAnalysis();
  const biblio = buildVerifiedBibliographyEtapa9();
  const hasSchinzel2000Bib = biblio.some(
    (b) => b.citationKey === 'Schinzel2000' && b.year === 2000 && /187.194/.test(b.venue)
  );
  const hasSchinzel2000Comp = laurent.primaryLiteratureComparison.some(
    (p) => p.originalityClassification === 'CUNOSCUT_IN_SCHINZEL_2000_FORMALIZAT_LEAN4' && /Schinzel \(2000\)/.test(p.citation)
  );
  const rationalExamplesOk = laurent.rationalPolynomialAndSchinzel2000Analysis.shiftedSubProgressionRationalExamples.every(
    (ex) => ex.rationalIdentityExists
  );
  record(
    'SECTION_6_SCHINZEL_2000_AND_REGISTRY',
    'SCHINZEL_01_LITERATURE_AND_RATIONAL_ANALYSIS',
    'Schinzel (2000) cited in primary bibliography & Sierpiński analysis; rational Int(Z) & shifted sub-progression examples verified',
    hasSchinzel2000Bib &&
      hasSchinzel2000Comp &&
      rationalExamplesOk &&
      laurent.rationalPolynomialAndSchinzel2000Analysis.intZReductionComputationalChecks.length === 5,
    `bib=${hasSchinzel2000Bib}, comp=${hasSchinzel2000Comp}, rationalExamples=${rationalExamplesOk}`
  );

  // --------------------------------------------------------------------------
  // SECTION 7: INDEPENDENT EXTERNAL TOOL CROSS-CHECKS & TAMPERED PROOF REJECTION
  // --------------------------------------------------------------------------
  console.log('\n[SECTION 7] External Tool Cross-Checks (CaDiCaL, drat-trim, Z3, cvc5, Standalone PC)');

  const extPhp = solveAndVerifyExternalSat('cadical', php32);
  const tamperedDrat = `${extPhp.dratText ?? '0'}\n999999 -0 00\n`;
  const tamperedDratCheck = verifyDratCertificate(php32, tamperedDrat);
  record(
    'SECTION_7_EXTERNAL_CROSSCHECK',
    'EXT_01_CADICAL_DRAT_TRIM_AND_TAMPER_REJECT',
    'CaDiCaL + drat-trim certifies PHP(3,2) UNSAT and strict DRAT verifier rejects trailing garbage after ⊥',
    extPhp.solverStatus === 'UNSAT' && extPhp.dratTrimCheck?.verified === true && tamperedDratCheck.verified === false,
    `cadical=${extPhp.solverStatus}, dratTrim=${extPhp.dratTrimCheck?.verified}, tamperedVerified=${tamperedDratCheck.verified}`
  );

  const pcValid = solvePolynomialCalculusF2(php32);
  const pcTampered = pcValid.proofCertificate
    ? {
        ...pcValid.proofCertificate,
        steps: pcValid.proofCertificate.steps.map((st, idx) =>
          idx === pcValid.proofCertificate!.steps.length - 1 ? { ...st, resultPoly: [] } : st
        ),
      }
    : null;
  const pcTamperedRes = pcTampered ? verifyPolynomialCalculusProofIndependently(php32, pcTampered) : { verified: true };
  record(
    'SECTION_7_EXTERNAL_CROSSCHECK',
    'EXT_02_STANDALONE_PC_ACCEPTS_GENUINE_REJECTS_TAMPERED',
    'Standalone PC verifier accepts valid PHP(3,2) PC(F2) certificate and rejects tampered conclusion',
    pcValid.verifiedIndependently === true && pcTamperedRes.verified === false,
    `valid=${pcValid.verifiedIndependently}, tamperedVerified=${pcTamperedRes.verified}`
  );

  const validSmt2 = `(set-logic QF_NIA)\n(assert (not (= (* 5 (* 2 (* 5 70))) (* 7 (+ (* 5 70) (* 2 70) (* 2 5))))))\n(check-sat)\n`;
  const forgedSmt2 = `(set-logic QF_NIA)\n(assert (not (= (* 5 (* 2 (* 5 71))) (* 7 (+ (* 5 71) (* 2 71) (* 2 5))))))\n(check-sat)\n`;
  const z3Valid = verifyWithZ3(validSmt2);
  const z3Fake = verifyWithZ3(forgedSmt2);
  const cvc5Valid = verifyWithCvc5(validSmt2);
  const cvc5Fake = verifyWithCvc5(forgedSmt2);
  record(
    'SECTION_7_EXTERNAL_CROSSCHECK',
    'EXT_03_Z3_AND_CVC5_ACCEPT_VALID_REJECT_FORGED',
    'Both Z3 and cvc5 verify valid 5/7=1/2+1/5+1/70 (UNSAT negation) and reject forged 5/7=1/2+1/5+1/71 (SAT negation)',
    z3Valid.verdict === 'UNSAT' && z3Fake.verdict === 'SAT' && cvc5Valid.verdict === 'UNSAT' && cvc5Fake.verdict === 'SAT',
    `z3=(${z3Valid.verdict},${z3Fake.verdict}), cvc5=(${cvc5Valid.verdict},${cvc5Fake.verdict})`
  );

  // --------------------------------------------------------------------------
  // PERSIST RAW RESULTS & SUMMARY
  // --------------------------------------------------------------------------
  const passedCount = checks.filter((c) => c.passed).length;
  const failedCount = checks.length - passedCount;
  const summary = {
    generatedAt: new Date().toISOString(),
    suite: 'etapa9CriticalKernelAdversarialSuite',
    totalChecks: checks.length,
    passedChecks: passedCount,
    failedChecks: failedCount,
    allPassed: failedCount === 0,
    checks,
  };

  const outPath = path.resolve(process.cwd(), 'research_archive', 'etapa9_critical_kernel_adversarial_results.json');
  fs.mkdirSync(path.dirname(outPath), { recursive: true });
  fs.writeFileSync(outPath, JSON.stringify(summary, null, 2), 'utf-8');

  console.log(`\n=== SUMMARY: ${passedCount}/${checks.length} PASSED (failed=${failedCount}) ===`);
  if (failedCount > 0) {
    process.exit(1);
  }
}

main().catch((err) => {
  console.error('FATAL:', err);
  process.exit(1);
});
