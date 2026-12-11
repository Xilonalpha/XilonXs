/**
 * XILONAI — Adaptive Multi-Paradigm Selection Orchestrator & International Benchmark Comparator.
 * Routes problems automatically across SAT (CDCL, CaDiCaL, Kissat), SMT (Z3),
 * Polynomial Calculus (F_2 / Q), Cutting Planes (Q Farkas), Exact Algebra (Gauss F_2 / BigInt Symbolic),
 * and Lean 4, enforcing verified cross-system transfers and minimal TCB checking.
 */

import { formatDimacs, solveCdcl, verifyRupCertificate, verifySatModel, type DimacsCnf } from '../engine/cdclSolver';
import {
  generateGraphColoringCnf,
  generatePigeonholeCnf,
  generateTseitinCnf,
} from '../engine/combinatorialGenerators';
import { generateSmtLib2 } from '../engine/exactAlgebraAndSmt';
import {
  analyzeSymmetriesAndReduce,
  discoverCnfInvariants,
  solveHybridAdaptive,
  solvePolynomialCalculusF2,
  solvePolynomialCalculusQ,
} from './algebraicAndHybridEngine';
import {
  transferCnfToLean4Verified,
  transferCnfToLinearQVerified,
  transferCnfToPolynomialIdealVerified,
  transferCnfToSmtLib2Verified,
  transferDratToLratVerified,
  type TransferCertificate,
} from './crossSystemTransfer';
import {
  solveAndVerifyExternalSat,
  verifyWithZ3,
} from './externalVerifiers';
import { generateDisguisedXor3Cnf } from './conjectureEngine';
import {
  generateCliqueColoringCnf,
  generateOrderingPrincipleCnf,
} from './proofComplexityComparator';
import {
  proveSymbolicMersenneLiftingParametric,
  proveSymbolicSparsePowerFamily,
  type ParametricProofCertificate,
} from './symbolicParametricProver';
import { trustedVerifyParametricProof, type TcbVerificationResult } from './trustedKernelChecker';

export type AdaptiveParadigm =
  | 'LEAN4_KERNEL_DIRECT'
  | 'EXACT_ALGEBRA_F2_GAUSS'
  | 'CUTTING_PLANES_FARKAS_Q'
  | 'CONSTRUCTIVE_ER_DRAT_LRAT'
  | 'POLYNOMIAL_CALCULUS_F2'
  | 'POLYNOMIAL_CALCULUS_Q'
  | 'SMT_Z3'
  | 'SAT_KISSAT'
  | 'SAT_CADICAL'
  | 'SAT_CDCL_INTERNAL'
  | 'SYMBOLIC_PARAMETRIC_BIGINT';

export interface AdaptiveOrchestrationResult {
  problemKind: 'CNF_DIMACS' | 'PARAMETRIC_ADDITION_CHAIN';
  selectedParadigm: AdaptiveParadigm;
  selectionRationale: string;
  candidateScores: Array<{ paradigm: AdaptiveParadigm; suitabilityScore: number; reason: string }>;
  outcome: 'SAT' | 'UNSAT' | 'PROVEN_PARAMETRIC' | 'INCONCLUSIVE';
  verifiedIndependently: boolean;
  transfersExecuted: TransferCertificate[];
  tcbVerification: TcbVerificationResult | null;
  parametricCertificate?: ParametricProofCertificate;
  elapsedMs: number;
}

/**
 * Inspects problem structure and automatically selects the optimal mathematical engine among
 * Lean 4, F_2 Gauss, Cutting Planes Q, ER-DRAT/LRAT, Polynomial Calculus, Z3, Kissat, CaDiCaL,
 * CDCL, and Unbounded Symbolic Parametric Proving, verifying every cross-system transfer.
 */
export function orchestrateAdaptiveProblem(
  input:
    | { kind: 'CNF_DIMACS'; cnf: DimacsCnf; preferExternalForLarge?: boolean }
    | { kind: 'PARAMETRIC_ADDITION_CHAIN'; schema: '2^k-1' | 'sparse_3pow' }
): AdaptiveOrchestrationResult {
  const t0 = performance.now();

  if (input.kind === 'PARAMETRIC_ADDITION_CHAIN') {
    const cert =
      input.schema === '2^k-1'
        ? proveSymbolicMersenneLiftingParametric()
        : proveSymbolicSparsePowerFamily();
    const tcb = trustedVerifyParametricProof(cert);
    return {
      problemKind: 'PARAMETRIC_ADDITION_CHAIN',
      selectedParadigm: 'SYMBOLIC_PARAMETRIC_BIGINT',
      selectionRationale:
        'Familie parametrică cu exponenți nelimitați: selectat motorul simbolic asociat regulilor universale Lean 4.14.0.',
      candidateScores: [
        { paradigm: 'SYMBOLIC_PARAMETRIC_BIGINT', suitabilityScore: 100, reason: 'Zero plafon pe exponenți + verificare TCB + reguli Lean 4.' },
        { paradigm: 'LEAN4_KERNEL_DIRECT', suitabilityScore: 90, reason: 'Regulile universale deja verificate formal în Lean 4.' },
      ],
      outcome: cert.verifiedByRules && tcb.verified ? 'PROVEN_PARAMETRIC' : 'INCONCLUSIVE',
      verifiedIndependently: cert.verifiedByRules && tcb.verified,
      transfersExecuted: [],
      tcbVerification: tcb,
      parametricCertificate: cert,
      elapsedMs: Number((performance.now() - t0).toFixed(2)),
    };
  }

  const cnf = input.cnf;
  const inv = discoverCnfInvariants(cnf);
  const sym = analyzeSymmetriesAndReduce(cnf);
  const candidates: AdaptiveOrchestrationResult['candidateScores'] = [];
  const transfers: TransferCertificate[] = [];

  if (sym.finiteDomainReductionNote && sym.finiteDomainReductionNote.includes('PHP_')) {
    candidates.push({
      paradigm: 'CONSTRUCTIVE_ER_DRAT_LRAT',
      suitabilityScore: 98,
      reason: 'Simetrie canonică PHP detectată -> reducere Extended Resolution (Θ(n⁴) pași DRAT, Θ(n³) variabile de extensie).',
    });
  }
  if (inv.detectedXorEquations >= Math.max(2, Math.floor(cnf.clauses.length / 8))) {
    candidates.push({
      paradigm: 'EXACT_ALGEBRA_F2_GAUSS',
      suitabilityScore: 97,
      reason: `${inv.detectedXorEquations} ecuații XOR extrase -> eliminare Gaussiană polinomială în F_2.`,
    });
  }
  if (inv.detectedMutexCliques >= 3 && cnf.numVars <= 45) {
    candidates.push({
      paradigm: 'CUTTING_PLANES_FARKAS_Q',
      suitabilityScore: 92,
      reason: `${inv.detectedMutexCliques} clici de excludere mutuală -> Farkas exact peste tăieturi clique.`,
    });
  }
  if (cnf.numVars <= 8) {
    candidates.push({
      paradigm: 'LEAN4_KERNEL_DIRECT',
      suitabilityScore: 89,
      reason: `Formulă booleană compactă (n=${cnf.numVars} ≤ 8) -> verificabilă exhaustiv în kernel-ul Lean 4.`,
    });
  }
  if (cnf.numVars <= 24) {
    candidates.push({
      paradigm: 'POLYNOMIAL_CALCULUS_F2',
      suitabilityScore: 80,
      reason: 'Sistem compact adecvat saturării multiliniare peste F_2.',
    });
  }
  candidates.push({
    paradigm: 'SMT_Z3',
    suitabilityScore: cnf.numVars <= 30 ? 84 : 74,
    reason: 'Motor SMT extern Z3 4.8.12 cu verificare model/UNSAT.',
  });
  candidates.push({
    paradigm: 'SAT_KISSAT',
    suitabilityScore: cnf.numVars > 25 ? 95 : 82,
    reason: 'Solver SAT nativ Kissat 4.0.4 cu certificat DRAT auditat de drat-trim.',
  });
  candidates.push({
    paradigm: 'SAT_CADICAL',
    suitabilityScore: cnf.numVars > 25 ? 94 : 81,
    reason: 'Solver SAT nativ CaDiCaL 3.1.0 cu certificat DRAT auditat.',
  });
  candidates.push({
    paradigm: 'SAT_CDCL_INTERNAL',
    suitabilityScore: 75,
    reason: 'CDCL intern XILONAI cu martor RUP verificabil.',
  });

  candidates.sort((a, b) => b.suitabilityScore - a.suitabilityScore);
  const top = candidates[0];

  // Execute top strategy cleanly and verify cross-system transfers
  if (
    top.paradigm === 'CONSTRUCTIVE_ER_DRAT_LRAT' ||
    top.paradigm === 'EXACT_ALGEBRA_F2_GAUSS' ||
    top.paradigm === 'CUTTING_PLANES_FARKAS_Q'
  ) {
    const hyb = solveHybridAdaptive(cnf, { runCdclBaseline: false });
    if (hyb.verifiedIndependently && (hyb.status === 'SAT' || hyb.status === 'UNSAT')) {
      if (hyb.certificate.kind === 'DRAT_PROOF') {
        transfers.push(transferDratToLratVerified(cnf, hyb.certificate.content).certificate);
      }
      if (top.paradigm === 'CUTTING_PLANES_FARKAS_Q') {
        transfers.push(transferCnfToLinearQVerified(cnf).certificate);
      }
      if (cnf.numVars <= 8) {
        transfers.push(transferCnfToLean4Verified(cnf, hyb.status, null, 'adaptive_hybrid').certificate);
      }
      return {
        problemKind: 'CNF_DIMACS',
        selectedParadigm: top.paradigm,
        selectionRationale: `${top.reason} (${hyb.selectionReason})`,
        candidateScores: candidates,
        outcome: hyb.status,
        verifiedIndependently: transfers.every((t) => t.preservedEquivalence),
        transfersExecuted: transfers,
        tcbVerification: null,
        elapsedMs: Number((performance.now() - t0).toFixed(2)),
      };
    }
  }

  if (top.paradigm === 'SAT_KISSAT' || top.paradigm === 'SAT_CADICAL' || input.preferExternalForLarge) {
    const extSolver = top.paradigm === 'SAT_CADICAL' ? 'cadical' : 'kissat';
    const ext = solveAndVerifyExternalSat(extSolver, cnf);
    if (ext.mathematicallyVerified && (ext.solverStatus === 'SAT' || ext.solverStatus === 'UNSAT')) {
      if (ext.dratText) {
        transfers.push(transferDratToLratVerified(cnf, ext.dratText).certificate);
      }
      if (cnf.numVars <= 24) {
        transfers.push(transferCnfToSmtLib2Verified(cnf, 'adaptive_ext'));
      }
      return {
        problemKind: 'CNF_DIMACS',
        selectedParadigm: extSolver === 'cadical' ? 'SAT_CADICAL' : 'SAT_KISSAT',
        selectionRationale: top.reason,
        candidateScores: candidates,
        outcome: ext.solverStatus,
        verifiedIndependently: transfers.every((t) => t.preservedEquivalence),
        transfersExecuted: transfers,
        tcbVerification: null,
        elapsedMs: Number((performance.now() - t0).toFixed(2)),
      };
    }
  }

  // Fallback / compact -> Z3 + Lean 4 + CDCL cross-verification
  const cdcl = solveCdcl(cnf, 20000);
  const cdclVer =
    cdcl.status === 'SAT' && cdcl.model
      ? verifySatModel(cnf, cdcl.model).valid
      : cdcl.status === 'UNSAT'
        ? verifyRupCertificate(cnf, cdcl.rupText).verified
        : false;

  if (cnf.numVars <= 8 && (cdcl.status === 'SAT' || cdcl.status === 'UNSAT')) {
    transfers.push(transferCnfToLean4Verified(cnf, cdcl.status, cdcl.model, 'adaptive_compact').certificate);
    transfers.push(transferCnfToPolynomialIdealVerified(cnf, 'F2'));
  }
  if (cnf.numVars <= 24) {
    transfers.push(transferCnfToSmtLib2Verified(cnf, 'adaptive_smt'));
  }

  return {
    problemKind: 'CNF_DIMACS',
    selectedParadigm:
      cnf.numVars <= 8 ? 'LEAN4_KERNEL_DIRECT' : 'SAT_CDCL_INTERNAL',
    selectionRationale:
      cnf.numVars <= 8
        ? 'Instanță compactă verificată concomitent prin CDCL, SMT/Z3, PC(F2) și compilare Lean 4.14.0.'
        : 'Rezolvată prin CDCL intern cu verificare RUP/model și transfer SMT.',
    candidateScores: candidates,
    outcome: cdcl.status === 'BUDGET_EXCEEDED' ? 'INCONCLUSIVE' : cdcl.status,
    verifiedIndependently: cdclVer && transfers.every((t) => t.preservedEquivalence),
    transfersExecuted: transfers,
    tcbVerification: null,
    elapsedMs: Number((performance.now() - t0).toFixed(2)),
  };
}

export interface BenchmarkInstanceComparison {
  instanceId: string;
  family: string;
  numVars: number;
  numClauses: number;
  expectedStatus: 'SAT' | 'UNSAT';
  xilonaiHybrid: {
    strategy: string;
    status: string;
    verified: boolean;
    costMetric: number;
    elapsedMs: number;
  };
  xilonaiCdcl: {
    status: string;
    conflicts: number;
    elapsedMs: number;
    verified: boolean;
  };
  cadical: {
    status: string;
    verifiedByDratTrimAndCpp: boolean;
    proofLinesOrModelSize: number;
    elapsedMs: number;
  };
  kissat: {
    status: string;
    verifiedByDratTrimAndCpp: boolean;
    proofLinesOrModelSize: number;
    elapsedMs: number;
  };
  z3: {
    status: string;
    verified: boolean;
    elapsedMs: number;
  };
  allToolsAgreeOnOutcome: boolean;
}

/**
 * Benchmarks XILONAI solvers head-to-head against international tools (CaDiCaL 3.1.0,
 * Kissat 4.0.4, Z3 4.8.12, drat-trim, cpp_verifier) on identical instances and conditions.
 */
export function runInternationalBenchmarkComparison(): {
  generatedAt: string;
  conditions: string;
  instances: BenchmarkInstanceComparison[];
  summary: {
    totalInstances: number;
    allAgreedCount: number;
    allVerifiedCount: number;
  };
} {
  const suite: Array<{ id: string; family: string; cnf: DimacsCnf; expected: 'SAT' | 'UNSAT' }> = [
    { id: 'PHP_4', family: 'Pigeonhole', cnf: generatePigeonholeCnf(4), expected: 'UNSAT' },
    { id: 'PHP_5', family: 'Pigeonhole', cnf: generatePigeonholeCnf(5), expected: 'UNSAT' },
    { id: 'PHP_6', family: 'Pigeonhole', cnf: generatePigeonholeCnf(6), expected: 'UNSAT' },
    { id: 'Tseitin_10_Twisted', family: 'Tseitin_3Reg', cnf: generateTseitinCnf(10, true, 'twisted').cnf, expected: 'UNSAT' },
    { id: 'Tseitin_12_Ladder', family: 'Tseitin_3Reg', cnf: generateTseitinCnf(12, true, 'ladder').cnf, expected: 'UNSAT' },
    { id: 'Disguised_XOR3_12', family: 'Masked_XOR', cnf: generateDisguisedXor3Cnf(12, true).cnf, expected: 'UNSAT' },
    { id: 'OP_5', family: 'OrderingPrinciple', cnf: generateOrderingPrincipleCnf(5), expected: 'UNSAT' },
    { id: 'K5_4col', family: 'CliqueColoring', cnf: generateCliqueColoringCnf(5), expected: 'UNSAT' },
    {
      id: 'Petersen_3col',
      family: 'GraphColoring_SAT',
      cnf: generateGraphColoringCnf(
        10,
        [
          [0, 1], [1, 2], [2, 3], [3, 4], [4, 0],
          [5, 7], [7, 9], [9, 6], [6, 8], [8, 5],
          [0, 5], [1, 6], [2, 7], [3, 8], [4, 9],
        ],
        3,
        'Petersen'
      ),
      expected: 'SAT',
    },
  ];

  const rows: BenchmarkInstanceComparison[] = [];

  for (const item of suite) {
    const hyb = solveHybridAdaptive(item.cnf, { runCdclBaseline: false });
    const tCdcl0 = performance.now();
    const cdcl = solveCdcl(item.cnf, 30000);
    const cdclMs = Number((performance.now() - tCdcl0).toFixed(2));
    const cdclVer =
      cdcl.status === 'SAT' && cdcl.model
        ? verifySatModel(item.cnf, cdcl.model).valid
        : cdcl.status === 'UNSAT'
          ? verifyRupCertificate(item.cnf, cdcl.rupText).verified
          : false;

    const tCad0 = performance.now();
    const cad = solveAndVerifyExternalSat('cadical', item.cnf);
    const cadMs = Number((performance.now() - tCad0).toFixed(2));

    const tKis0 = performance.now();
    const kis = solveAndVerifyExternalSat('kissat', item.cnf);
    const kisMs = Number((performance.now() - tKis0).toFixed(2));

    const tZ30 = performance.now();
    const z3 = verifyWithZ3(generateSmtLib2(item.cnf, item.id), item.cnf);
    const z3Ms = Number((performance.now() - tZ30).toFixed(2));
    const z3Status = z3.verdict ?? 'ERROR';

    const agree =
      hyb.status === item.expected &&
      cdcl.status === item.expected &&
      cad.solverStatus === item.expected &&
      kis.solverStatus === item.expected &&
      z3Status === item.expected;

    rows.push({
      instanceId: item.id,
      family: item.family,
      numVars: item.cnf.numVars,
      numClauses: item.cnf.clauses.length,
      expectedStatus: item.expected,
      xilonaiHybrid: {
        strategy: hyb.selectedStrategy,
        status: hyb.status,
        verified: hyb.verifiedIndependently,
        costMetric: hyb.hybridCostMetric,
        elapsedMs: Number(hyb.elapsedMs.toFixed(2)),
      },
      xilonaiCdcl: {
        status: cdcl.status,
        conflicts: cdcl.stats.conflicts,
        elapsedMs: cdclMs,
        verified: cdclVer,
      },
      cadical: {
        status: cad.solverStatus,
        verifiedByDratTrimAndCpp: cad.mathematicallyVerified,
        proofLinesOrModelSize: cad.dratText ? cad.dratText.trim().split('\n').length : cad.model?.length ?? 0,
        elapsedMs: cadMs,
      },
      kissat: {
        status: kis.solverStatus,
        verifiedByDratTrimAndCpp: kis.mathematicallyVerified,
        proofLinesOrModelSize: kis.dratText ? kis.dratText.trim().split('\n').length : kis.model?.length ?? 0,
        elapsedMs: kisMs,
      },
      z3: {
        status: z3Status,
        verified: Boolean(z3.verified),
        elapsedMs: z3Ms,
      },
      allToolsAgreeOnOutcome: agree,
    });
  }

  return {
    generatedAt: new Date().toISOString(),
    conditions:
      'Execuție secvențială pe același container Linux, aceeași intrare DIMACS CNF/SMT2, fără limite preferențiale; fiecare ieșire este verificată matematic independent.',
    instances: rows,
    summary: {
      totalInstances: rows.length,
      allAgreedCount: rows.filter((r) => r.allToolsAgreeOnOutcome).length,
      allVerifiedCount: rows.filter(
        (r) =>
          r.xilonaiHybrid.verified &&
          r.xilonaiCdcl.verified &&
          r.cadical.verifiedByDratTrimAndCpp &&
          r.kissat.verifiedByDratTrimAndCpp &&
          r.z3.verified
      ).length,
    },
  };
}
