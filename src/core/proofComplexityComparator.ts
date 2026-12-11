/**
 * XILONAI — Multi-Proof-System Empirical Complexity Comparator (Etapa 9 Extended).
 * Audit-hardened guarantees:
 *   1. ZERO hardcoded/preset conclusions: every summary number is computed directly from live execution rows.
 *   2. Empirical width-size diagnostic inspired by BSW (2001) using natural logarithm ln (base e):
 *        BSW_indicator = (ln(S) * n) / max(1, w_max - w_0)^2
 *      with explicit logBase: 'e', numVars n, initialClauseWidth w_0, and maxDerivedWidth w_max.
 *   3. NEVER infers asymptotic separations from finite experiments (`asymptoticExtrapolationAllowed: false`).
 *   4. NEVER marks external verification as succeeded if the external tool was not actually executed.
 *   5. Rigorous measurement unit definitions for every proof system + standalone PC proof verification.
 */

import { formatDimacs, solveCdcl, verifyRupCertificate, type DimacsCnf } from '../engine/cdclSolver';
import {
  generateGraphColoringCnf,
  generatePigeonholeCnf,
  generateTseitinCnf,
} from '../engine/combinatorialGenerators';
import {
  extractXorAndSolveF2,
  solveCuttingPlanesExact,
  solvePolynomialCalculusF2,
  solvePolynomialCalculusQ,
} from './algebraicAndHybridEngine';
import {
  convertDratToLrat,
  generateConstructivePhpDrat,
  verifyDratCertificate,
  verifyLratCertificate,
} from './dratLratEngine';
import {
  solveAndVerifyExternalSat,
  verifyWithLratCheck,
} from './externalVerifiers';

/**
 * Generates Ordering Principle (GT_n / OP_n):
 * n elements without a minimal element under strict transitive total order.
 */
export function generateOrderingPrincipleCnf(n: number): DimacsCnf {
  const N = Math.max(3, Math.min(12, n));
  const idxMap = new Map<string, number>();
  let nextVar = 1;
  for (let i = 0; i < N; i++) {
    for (let j = 0; j < N; j++) {
      if (i !== j) idxMap.set(`${i},${j}`, nextVar++);
    }
  }
  const v = (i: number, j: number) => idxMap.get(`${i},${j}`)!;
  const clauses: number[][] = [];

  for (let i = 0; i < N; i++) {
    for (let j = i + 1; j < N; j++) {
      clauses.push([-v(i, j), -v(j, i)]);
    }
  }
  for (let i = 0; i < N; i++) {
    for (let j = 0; j < N; j++) {
      if (i === j) continue;
      for (let k = 0; k < N; k++) {
        if (k === i || k === j) continue;
        clauses.push([-v(i, j), -v(j, k), v(i, k)]);
      }
    }
  }
  for (let i = 0; i < N; i++) {
    const cl: number[] = [];
    for (let j = 0; j < N; j++) {
      if (j !== i) cl.push(v(j, i));
    }
    clauses.push(cl);
  }

  return {
    numVars: nextVar - 1,
    clauses,
    comments: [`Ordering Principle OP_${N} (Krishnamurthy / Stalmarck / Bonet-Galesi)`],
    parseWarnings: [],
  };
}

/**
 * Generates Clique Coloring K_{k} with (k-1) colors (e.g. K_4 in 3 colors, K_5 in 4 colors).
 */
export function generateCliqueColoringCnf(cliqueSize: number): DimacsCnf {
  const k = Math.max(3, Math.min(8, cliqueSize));
  const edges: Array<[number, number]> = [];
  for (let u = 0; u < k; u++) {
    for (let v = u + 1; v < k; v++) edges.push([u, v]);
  }
  return generateGraphColoringCnf(k, edges, k - 1, `K_${k}_in_${k - 1}_colors`);
}

export interface ProofSystemUnitDefinition {
  system: string;
  primarySizeUnit: string;
  secondaryComplexityUnit: string;
  verificationStandard: string;
}

export interface MultiSystemComparisonRow {
  family: string;
  param: number | string;
  numVars: number;
  numClauses: number;
  initialMaxClauseWidth: number;
  resolutionCdcl: {
    status: string;
    conflicts: number;
    rupSteps: number;
    maxClauseWidth: number;
    avgClauseWidth: number;
    verified: boolean;
  };
  externalCadical?: {
    executed: boolean;
    status: string;
    verifiedByDratTrimAndCpp: boolean;
    dratLines: number;
  };
  polynomialCalculusF2: {
    executed: boolean;
    status: string;
    steps: number;
    monomials: number;
    verifiedIndependently: boolean;
  };
  polynomialCalculusQ: {
    executed: boolean;
    status: string;
    steps: number;
    monomials: number;
    verifiedIndependently: boolean;
  };
  cuttingPlanesQ: {
    executed: boolean;
    status: string;
    cliquesDetected: number;
    farkasVerified: boolean;
  };
  extendedFregeDrat?: {
    executed: boolean;
    steps: number;
    extensionVars: number;
    verifiedDrat: boolean;
    externalLratCheckExecuted: boolean;
    verifiedLratCheck: boolean;
  };
}

export interface BswFiniteObservation {
  family: string;
  param: number | string;
  numVars: number;
  initialWidthW0: number;
  maxWidth: number;
  widthGap: number;
  proofLength: number;
  logBase: 'e';
  bswNormalizedIndicator: number;
  bswTheoreticalRatioHint: string;
}

export const PROOF_SYSTEM_MEASUREMENT_UNITS: ProofSystemUnitDefinition[] = [
  {
    system: 'Resolution (CDCL / RUP)',
    primarySizeUnit: 'rupSteps (număr clauze RUP derivate, inclusiv ⊥) & conflicts (conflicte 1-UIP)',
    secondaryComplexityUnit: 'maxClauseWidth (lățime maximă clauză în literali) & avgClauseWidth',
    verificationStandard: 'Verificare RUP exactă în TS (verifyRupCertificate)',
  },
  {
    system: 'External SAT (CaDiCaL 3.1.0)',
    primarySizeUnit: 'dratLines (linii de adăugare/ștergere în certificatul DRAT)',
    secondaryComplexityUnit: 'executed (bool) + verifiedByDratTrimAndCpp (bool)',
    verificationStandard: 'Verificare duală independentă drat-trim + C++17 (numai dacă executed=true)',
  },
  {
    system: 'Polynomial Calculus (F_2 & Q)',
    primarySizeUnit: 'steps (număr pași expliciți în certificatul algebric: CLAUSE_AXIOM, BOOLEAN_AXIOM, LINEAR_COMB, MUL_VAR, SCALE)',
    secondaryComplexityUnit: 'monomials (dimensiune bază eșalon) & maxDegreeObserved',
    verificationStandard: 'Reluare algebrică completă prin verificatorul standalone pcProofVerifier.ts',
  },
  {
    system: 'Cutting Planes / LP (Q Farkas)',
    primarySizeUnit: 'cliquesDetected (tăieturi clique CG rang 1) & constraintsCount',
    secondaryComplexityUnit: 'farkasVerified (verificare multiplicatori y ≥ 0 în BigRat)',
    verificationStandard: 'Verificare duală exactă Farkas în aritmetică BigInt/BigRat',
  },
  {
    system: 'Extended Resolution / ER-DRAT / LRAT',
    primarySizeUnit: 'steps (pași DRAT constructivi: exact (3n^4+14n^3+3n^2-8n)/12 pe PHP_n)',
    secondaryComplexityUnit: 'extensionVars (variabile de extensie Tseitin: exact (n^3-n)/3 pe PHP_n)',
    verificationStandard: 'Verificare DRAT TS + LRAT TS + binar extern lrat-check (numai dacă externalLratCheckExecuted=true)',
  },
];

/**
 * Runs a strictly empirical multi-proof-system comparison over finite benchmark instances.
 * All observations and statistics are computed dynamically from real execution rows;
 * zero preset conclusions and zero asymptotic extrapolation from finite data.
 */
export function runMultiSystemProofComplexityStudy(): {
  generatedAt: string;
  asymptoticExtrapolationAllowed: false;
  experimentalScopeCaveat: string;
  measurementUnits: ProofSystemUnitDefinition[];
  rows: MultiSystemComparisonRow[];
  widthLengthObservations: BswFiniteObservation[];
  computedSummaryStatistics: {
    totalInstancesEvaluated: number;
    cdclUnsatVerifiedCount: number;
    cadicalExecutedCount: number;
    cadicalVerifiedCount: number;
    pcF2UnsatIndependentlyVerifiedCount: number;
    pcQUnsatIndependentlyVerifiedCount: number;
    cuttingPlanesFarkasVerifiedCount: number;
    erDratLratVerifiedCount: number;
    tseitin12F2GaussianOps: number;
    tseitin12F2Verified: boolean;
  };
  separationsObserved: string[];
} {
  const rows: MultiSystemComparisonRow[] = [];
  const widthObs: BswFiniteObservation[] = [];

  const analyzeInstance = (
    family: string,
    param: number | string,
    cnf: DimacsCnf,
    opts: { runCadical?: boolean; phpN?: number } = {}
  ) => {
    const initialW0 = cnf.clauses.reduce((mx, cl) => Math.max(mx, cl.length), 0);
    const cdcl = solveCdcl(cnf, 20000);
    const cdclVer = cdcl.status === 'UNSAT' ? verifyRupCertificate(cnf, cdcl.rupText).verified : false;
    const widths = cdcl.rupProof.map((s) => s.clause.length);
    const maxW = widths.reduce((m, w) => Math.max(m, w), initialW0);
    const avgW = widths.length ? Number((widths.reduce((a, b) => a + b, 0) / widths.length).toFixed(2)) : 0;

    const runPcF2 = cnf.numVars <= 24;
    const pcF2 = runPcF2
      ? solvePolynomialCalculusF2(cnf, 3, 280)
      : { status: 'SKIPPED_BUDGET', steps: 0, monomialCount: 0, verifiedIndependently: false };

    const runPcQ = cnf.numVars <= 18;
    const pcQ = runPcQ
      ? solvePolynomialCalculusQ(cnf, 3, 240)
      : { status: 'SKIPPED_BUDGET', steps: 0, monomialCount: 0, verifiedIndependently: false };

    const runCp = cnf.numVars <= 72;
    const cp = runCp
      ? solveCuttingPlanesExact(cnf)
      : { status: 'SKIPPED_BUDGET', detectedCliques: 0, farkasVerified: false };

    const row: MultiSystemComparisonRow = {
      family,
      param,
      numVars: cnf.numVars,
      numClauses: cnf.clauses.length,
      initialMaxClauseWidth: initialW0,
      resolutionCdcl: {
        status: cdcl.status,
        conflicts: cdcl.stats.conflicts,
        rupSteps: cdcl.rupProof.length,
        maxClauseWidth: maxW,
        avgClauseWidth: avgW,
        verified: cdclVer,
      },
      polynomialCalculusF2: {
        executed: runPcF2,
        status: pcF2.status,
        steps: pcF2.steps,
        monomials: pcF2.monomialCount,
        verifiedIndependently: runPcF2 ? Boolean(pcF2.verifiedIndependently) : false,
      },
      polynomialCalculusQ: {
        executed: runPcQ,
        status: pcQ.status,
        steps: pcQ.steps,
        monomials: pcQ.monomialCount,
        verifiedIndependently: runPcQ ? Boolean(pcQ.verifiedIndependently) : false,
      },
      cuttingPlanesQ: {
        executed: runCp,
        status: cp.status,
        cliquesDetected: cp.detectedCliques,
        farkasVerified: runCp ? Boolean(cp.farkasVerified) : false,
      },
    };

    if (opts.runCadical) {
      const ext = solveAndVerifyExternalSat('cadical', cnf);
      const executed = ext.solverStatus === 'SAT' || ext.solverStatus === 'UNSAT';
      row.externalCadical = {
        executed,
        status: ext.solverStatus,
        verifiedByDratTrimAndCpp: executed && Boolean(ext.mathematicallyVerified),
        dratLines: ext.dratText ? ext.dratText.trim().split('\n').length : 0,
      };
    }

    if (opts.phpN !== undefined) {
      const er = generateConstructivePhpDrat(opts.phpN);
      const lrat = convertDratToLrat(cnf, er.dratText);
      const dOk = verifyDratCertificate(cnf, er.dratText).verified;
      const lratTsOk = verifyLratCertificate(cnf, lrat).verified;
      const extLrat = verifyWithLratCheck(formatDimacs(cnf), lrat);
      const extExecuted = Boolean(extLrat.executed);
      row.extendedFregeDrat = {
        executed: true,
        steps: er.totalSteps,
        extensionVars: er.extensionVarsUsed,
        verifiedDrat: dOk,
        externalLratCheckExecuted: extExecuted,
        verifiedLratCheck: lratTsOk && extExecuted && Boolean(extLrat.verified),
      };
    }

    rows.push(row);

    // Exact Ben-Sasson–Wigderson (2001) dimensionless indicator using natural log (base e):
    // BSW concerns minimum resolution width and proof size; observed RUP width is not minimum width.  <=>  (ln(S) * n) / max(1, w - w0)^2 = Omega(1)
    const widthGap = Math.max(1, maxW - initialW0);
    const proofLen = cdcl.rupProof.length;
    const bswVal =
      proofLen > 0
        ? Number(((Math.log(proofLen) * cnf.numVars) / (widthGap * widthGap)).toFixed(4))
        : 0;
    if (cdcl.status === 'UNSAT' && cdclVer && proofLen > 0) widthObs.push({
      family,
      param,
      numVars: cnf.numVars,
      initialWidthW0: initialW0,
      maxWidth: maxW,
      widthGap,
      proofLength: proofLen,
      logBase: 'e',
      bswNormalizedIndicator: bswVal,
      bswTheoreticalRatioHint: `ln(S)*n / max(1, w_max - w_0)^2 = ${bswVal} (base=e, S=${proofLen}, n=${cnf.numVars}, w_max=${maxW}, w_0=${initialW0})`,
    });
  };

  for (const n of [3, 4, 5, 6, 7]) {
    analyzeInstance('PHP_n^{n+1}', n, generatePigeonholeCnf(n), {
      runCadical: n <= 6,
      phpN: n,
    });
  }
  for (const v of [6, 8, 10, 12]) {
    analyzeInstance('Tseitin_Ladder', v, generateTseitinCnf(v, true, 'ladder').cnf, { runCadical: true });
    analyzeInstance('Tseitin_Twisted', v, generateTseitinCnf(v, true, 'twisted').cnf, { runCadical: true });
  }
  for (const n of [4, 5, 6]) {
    analyzeInstance('Ordering_Principle_OP_n', n, generateOrderingPrincipleCnf(n), { runCadical: true });
  }
  for (const k of [4, 5]) {
    analyzeInstance('Clique_Coloring_K_k', k, generateCliqueColoringCnf(k), { runCadical: true });
  }

  const f2Check = extractXorAndSolveF2(generateTseitinCnf(12, true, 'twisted').cnf);

  // Dynamically derive ALL summary statistics & finite observations strictly from `rows` (ZERO hardcoded numbers!)
  const phpRows = rows.filter((r) => r.family === 'PHP_n^{n+1}');
  const phpMaxRow = phpRows[phpRows.length - 1];
  const ladderRows = rows.filter((r) => r.family === 'Tseitin_Ladder');
  const twistedRows = rows.filter((r) => r.family === 'Tseitin_Twisted');
  const opRows = rows.filter((r) => r.family === 'Ordering_Principle_OP_n');
  const cliqueRows = rows.filter((r) => r.family === 'Clique_Coloring_K_k');

  const computedSummaryStatistics = {
    totalInstancesEvaluated: rows.length,
    cdclUnsatVerifiedCount: rows.filter((r) => r.resolutionCdcl.status === 'UNSAT' && r.resolutionCdcl.verified).length,
    cadicalExecutedCount: rows.filter((r) => r.externalCadical?.executed).length,
    cadicalVerifiedCount: rows.filter((r) => r.externalCadical?.executed && r.externalCadical.verifiedByDratTrimAndCpp).length,
    pcF2UnsatIndependentlyVerifiedCount: rows.filter(
      (r) => r.polynomialCalculusF2.executed && r.polynomialCalculusF2.status === 'UNSAT' && r.polynomialCalculusF2.verifiedIndependently
    ).length,
    pcQUnsatIndependentlyVerifiedCount: rows.filter(
      (r) => r.polynomialCalculusQ.executed && r.polynomialCalculusQ.status === 'UNSAT' && r.polynomialCalculusQ.verifiedIndependently
    ).length,
    cuttingPlanesFarkasVerifiedCount: rows.filter(
      (r) => r.cuttingPlanesQ.executed && r.cuttingPlanesQ.farkasVerified
    ).length,
    erDratLratVerifiedCount: rows.filter(
      (r) => r.extendedFregeDrat?.verifiedDrat && r.extendedFregeDrat.verifiedLratCheck
    ).length,
    tseitin12F2GaussianOps: f2Check.gaussianOps,
    tseitin12F2Verified: f2Check.status === 'UNSAT' && f2Check.verifiedIndependent,
  };

  const separationsObserved: string[] = [];
  if (phpMaxRow) {
    separationsObserved.push(
      `[OBSERVAȚIE FINITĂ PHP n=${phpMaxRow.param}] ER-DRAT constructiv: ${phpMaxRow.extendedFregeDrat?.steps ?? 'N/A'} pași (${phpMaxRow.extendedFregeDrat?.extensionVars ?? 'N/A'} var extensie, lrat-check=${phpMaxRow.extendedFregeDrat?.verifiedLratCheck ?? false}) vs CDCL/RUP: ${phpMaxRow.resolutionCdcl.conflicts} conflicte / ${phpMaxRow.resolutionCdcl.rupSteps} pași RUP (status=${phpMaxRow.resolutionCdcl.status}) și Cutting Planes Q: ${phpMaxRow.cuttingPlanesQ.cliquesDetected} clici (farkasVerified=${phpMaxRow.cuttingPlanesQ.farkasVerified}).`
    );
  }
  if (ladderRows.length > 0 && twistedRows.length > 0) {
    const maxLadderW = Math.max(...ladderRows.map((r) => r.resolutionCdcl.maxClauseWidth));
    const maxTwistedW = Math.max(...twistedRows.map((r) => r.resolutionCdcl.maxClauseWidth));
    separationsObserved.push(
      `[OBSERVAȚIE FINITĂ Tseitin v=6..12] Lățime maximă RUP observată: Ladder=${maxLadderW}, Twisted=${maxTwistedW}; eliminare Gaussiană F_2 pe Twisted v=12: ${f2Check.gaussianOps} operații (verified=${computedSummaryStatistics.tseitin12F2Verified}).`
    );
  }
  if (opRows.length > 0) {
    const maxOpConflicts = Math.max(...opRows.map((r) => r.resolutionCdcl.conflicts));
    const maxOpW = Math.max(...opRows.map((r) => r.resolutionCdcl.maxClauseWidth));
    separationsObserved.push(
      `[OBSERVAȚIE FINITĂ OP_n n=4..6] CDCL/RUP max conflicte=${maxOpConflicts}, max lățime=${maxOpW}; CaDiCaL verificat=${opRows.filter((r) => r.externalCadical?.verifiedByDratTrimAndCpp).length}/${opRows.length}.`
    );
  }
  if (cliqueRows.length > 0) {
    separationsObserved.push(
      `[OBSERVAȚIE FINITĂ Clique K_4,K_5] Cutting Planes Q Farkas verificat=${cliqueRows.filter((r) => r.cuttingPlanesQ.farkasVerified).length}/${cliqueRows.length}; CDCL/RUP verificat=${cliqueRows.filter((r) => r.resolutionCdcl.verified).length}/${cliqueRows.length}.`
    );
  }
  separationsObserved.push(
    `[AVERTISMENT METODOLOGIC] Toate cifrele de mai sus provin din instanțe finite (n ≤ 12) și NU constituie dovezi de separare asimptotică; indicatorul empiric nu certifică limite inferioare și nu demonstrează separări asimptotice.`
  );

  return {
    generatedAt: new Date().toISOString(),
    asymptoticExtrapolationAllowed: false,
    experimentalScopeCaveat:
      'Măsurătorile din acest modul sunt exclusiv observații empirice pe instanțe finite; nicio separare asimptotică nu este dedusă din date finite.',
    measurementUnits: PROOF_SYSTEM_MEASUREMENT_UNITS,
    rows,
    widthLengthObservations: widthObs,
    computedSummaryStatistics,
    separationsObserved,
  };
}
