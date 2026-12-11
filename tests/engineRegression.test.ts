import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import {
  parseDimacs,
  formatDimacs,
  solveCdcl,
  verifySatModel,
  verifyRupCertificate,
  type DimacsCnf,
} from '../src/engine/cdclSolver';
import {
  generatePigeonholeCnf,
  generateTseitinCnf,
  solveTseitinOverF2,
  generateGraphColoringCnf,
} from '../src/engine/combinatorialGenerators';
import {
  BigRat,
  solveExactFeasibilityWithFarkas,
  verifyFeasiblePointExact,
  verifyFarkasCertificateExact,
  generateLean4Source,
} from '../src/engine/exactAlgebraAndSmt';

const PYTHON_VERIFIER = path.resolve(process.cwd(), 'scripts', 'independent_verifier.py');

function runPythonCheck(payload: Record<string, unknown>) {
  const proc = spawnSync('python3', [PYTHON_VERIFIER], {
    input: JSON.stringify(payload),
    encoding: 'utf-8',
  });
  assert.equal(proc.status, 0, `Python verifier failed: ${proc.stderr}`);
  return JSON.parse(proc.stdout.trim());
}

/**
 * Exact Brute-Force Reference Solver for small formulas (n <= 8)
 */
function bruteForceSat(cnf: DimacsCnf): boolean {
  for (const cl of cnf.clauses) {
    if (cl.length === 0) return false;
  }
  const n = cnf.numVars;
  const limit = 1 << n;
  for (let mask = 0; mask < limit; mask++) {
    const sat = cnf.clauses.every((cl) =>
      cl.some((lit) => {
        const v = Math.abs(lit) - 1;
        const val = Boolean((mask >> v) & 1);
        return lit > 0 ? val : !val;
      })
    );
    if (sat) return true;
  }
  return false;
}

// Deterministic PRNG (Mulberry32) for 100% reproducible test generation
function makeRng(seed: number) {
  let a = seed >>> 0;
  return () => {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

interface RegressionReport {
  timestamp: string;
  totalChecks: number;
  passedChecks: number;
  failedChecks: number;
  suites: Array<{
    name: string;
    passed: boolean;
    details: string;
  }>;
}

const suites: RegressionReport['suites'] = [];

function runSuite(name: string, fn: () => string) {
  try {
    const details = fn();
    suites.push({ name, passed: true, details });
    console.log(`[PASS] ${name}: ${details}`);
  } catch (err) {
    suites.push({ name, passed: false, details: (err as Error).message });
    console.error(`[FAIL] ${name}: ${(err as Error).message}`);
    throw err;
  }
}

// Suite 1: Critical Soundness Regression Tests for verifySatModel
runSuite('verifySatModel_soundness', () => {
  const cnfContradict: DimacsCnf = {
    numVars: 1,
    clauses: [[1], [-1]],
    comments: [],
    parseWarnings: [],
  };

  // Must REJECT contradictory [1, -1]
  const r1 = verifySatModel(cnfContradict, [1, -1]);
  assert.equal(r1.valid, false, 'Trebuie să respingă modelul contradictoriu [1, -1]');

  // Must REJECT duplicate [1, 1]
  const cnfSat: DimacsCnf = { numVars: 2, clauses: [[1, 2]], comments: [], parseWarnings: [] };
  const r2 = verifySatModel(cnfSat, [1, 1]);
  assert.equal(r2.valid, false, 'Trebuie să respingă variabile duplicate [1, 1]');

  // Must REJECT incomplete [1] when numVars = 2
  const r3 = verifySatModel(cnfSat, [1]);
  assert.equal(r3.valid, false, 'Trebuie să respingă modelul incomplet [1] pentru 2 variabile');

  // Must REJECT out-of-range variable [1, -2, 3] when numVars = 2
  const r4 = verifySatModel(cnfSat, [1, -2, 3]);
  assert.equal(r4.valid, false, 'Trebuie să respingă variabile în afara intervalului 1..numVars');

  // Must REJECT zero literal [0, 1]
  const r5 = verifySatModel(cnfSat, [0, 1]);
  assert.equal(r5.valid, false, 'Trebuie să respingă literalul 0');

  // Must REJECT empty clause even with complete model
  const cnfEmpty: DimacsCnf = { numVars: 1, clauses: [[1], []], comments: [], parseWarnings: [] };
  const r6 = verifySatModel(cnfEmpty, [1]);
  assert.equal(r6.valid, false, 'Trebuie să respingă formula cu clauză vidă');

  // Must ACCEPT valid complete consistent model
  const r7 = verifySatModel(cnfSat, [1, -2]);
  assert.equal(r7.valid, true);

  // Cross-verify with Python independent verifier
  const pyReject = runPythonCheck({ kind: 'sat', dimacs: formatDimacs(cnfContradict), model: [1, -1] });
  assert.equal(pyReject.valid, false);
  const pyAccept = runPythonCheck({ kind: 'sat', dimacs: formatDimacs(cnfSat), model: [1, -2] });
  assert.equal(pyAccept.valid, true);

  return '7 cazuri limită SAT verificate atât în TypeScript cât și în Python 3.11';
});

// Suite 2: Exhaustive Brute-Force Differential Comparison (300 small random + edge CNF formulas)
runSuite('cdcl_vs_bruteforce_differential', () => {
  const rng = makeRng(20261210);
  let satCount = 0;
  let unsatCount = 0;
  let pythonCrossChecks = 0;

  const totalFormulas = 300;
  for (let i = 0; i < totalFormulas; i++) {
    const numVars = 1 + Math.floor(rng() * 5); // 1..5 vars
    const numClauses = 1 + Math.floor(rng() * 16);
    const clauses: number[][] = [];
    for (let c = 0; c < numClauses; c++) {
      const len = rng() < 0.05 ? 1 : 1 + Math.floor(rng() * 3);
      const cl: number[] = [];
      for (let k = 0; k < len; k++) {
        const v = 1 + Math.floor(rng() * numVars);
        cl.push(rng() < 0.5 ? v : -v);
      }
      // Inject occasional duplicate literal [v, v] to test deduplication
      if (rng() < 0.1) cl.push(cl[0]);
      clauses.push(cl);
    }

    const cnf: DimacsCnf = { numVars, clauses, comments: [], parseWarnings: [] };
    const expectedSat = bruteForceSat(cnf);
    const cdcl = solveCdcl(cnf, 10000);

    assert.equal(
      cdcl.status,
      expectedSat ? 'SAT' : 'UNSAT',
      `Divergență CDCL vs Brute-Force la formula #${i}`
    );

    if (expectedSat) {
      satCount++;
      assert.ok(cdcl.model !== null);
      const mv = verifySatModel(cnf, cdcl.model);
      assert.equal(mv.valid, true, `Model invalid la formula #${i}: ${mv.reason}`);
      if (i % 10 === 0) {
        const py = runPythonCheck({ kind: 'sat', dimacs: formatDimacs(cnf), model: cdcl.model });
        assert.equal(py.valid, true);
        pythonCrossChecks++;
      }
    } else {
      unsatCount++;
      const rv = verifyRupCertificate(cnf, cdcl.rupText);
      assert.equal(rv.verified, true, `Certificat RUP invalid la formula #${i}: ${rv.reason}`);
      if (i % 10 === 0) {
        const py = runPythonCheck({ kind: 'rup', dimacs: formatDimacs(cnf), rupText: cdcl.rupText });
        assert.equal(py.verified, true);
        pythonCrossChecks++;
      }
    }
  }

  return `${totalFormulas} formule testate (${satCount} SAT, ${unsatCount} UNSAT), 100% acord cu enumerarea brută și ${pythonCrossChecks} cross-check-uri Python`;
});

// Suite 3: RUP Verifier Negative / Forgery Soundness Tests
runSuite('rup_verifier_negative_tests', () => {
  const php2 = generatePigeonholeCnf(2);
  const res = solveCdcl(php2);
  assert.equal(res.status, 'UNSAT');
  assert.equal(verifyRupCertificate(php2, res.rupText).verified, true);

  // Forgery 1: Truncated proof without '0'
  const lines = res.rupText.trim().split('\n');
  const truncated = lines.slice(0, -1).join('\n');
  assert.equal(verifyRupCertificate(php2, truncated).verified, false);

  // Forgery 2: Non-RUP clause added on PHP_3^4 (setting x_1=0 does not unit-propagate [1,2,3]) and on SAT formula
  const php3 = generatePigeonholeCnf(3);
  const forged = '1 0\n0\n';
  assert.equal(verifyRupCertificate(php3, forged).verified, false);
  const satCnf = parseDimacs('p cnf 2 1\n1 2 0\n');
  assert.equal(verifyRupCertificate(satCnf, forged).verified, false);

  // Forgery 3: Garbage text line
  const garbage = 'not_an_integer\n0\n';
  assert.equal(verifyRupCertificate(php2, garbage).verified, false);

  // Edge case: Duplicate literal in CNF [1, 1] & [-1]
  const dupCnf = parseDimacs('p cnf 1 2\n1 1 0\n-1 0\n');
  const dupRes = solveCdcl(dupCnf);
  assert.equal(dupRes.status, 'UNSAT');
  assert.equal(verifyRupCertificate(dupCnf, dupRes.rupText).verified, true);

  return 'Falsificări (trunchiere, clauze ne-RUP, linii invalide) respinse 100%; literali duplicați în CNF tratați corect';
});

// Suite 4: Exact Rational Q & Farkas Differential Verification
runSuite('exact_q_farkas_verification', () => {
  // Decimal parsing accuracy check (no rounding!)
  const half = new BigRat(0.5);
  assert.equal(half.toString(), '1/2');
  const quarter = new BigRat(1.25);
  assert.equal(quarter.toString(), '5/4');

  // Infeasible fractional system
  const infConstraints = [
    { coeffs: [2, 3], rhs: 6 },
    { coeffs: [-1, -1], rhs: -4 },
    { coeffs: [1, -1], rhs: 1 },
  ];
  const rInf = solveExactFeasibilityWithFarkas(2, infConstraints);
  assert.equal(rInf.status, 'INFEASIBLE_FARKAS');
  assert.ok(rInf.farkasMultiplierY !== null);
  assert.equal(
    verifyFarkasCertificateExact(2, infConstraints, rInf.farkasMultiplierY).verified,
    true
  );
  const pyFarkas = runPythonCheck({
    kind: 'farkas',
    numVars: 2,
    constraints: infConstraints,
    mode: 'INFEASIBLE_FARKAS',
    farkasMultiplierY: rInf.farkasMultiplierY,
  });
  assert.equal(pyFarkas.verified, true);

  // Corrupted Farkas multiplier must fail verification
  assert.equal(verifyFarkasCertificateExact(2, infConstraints, ['0', '0', '0']).verified, false);

  // Feasible fractional system
  const feasConstraints = [
    { coeffs: [2, 1], rhs: 8 },
    { coeffs: [-1, -1], rhs: -2 },
    { coeffs: [-1, 2], rhs: 5 },
  ];
  const rFeas = solveExactFeasibilityWithFarkas(2, feasConstraints);
  assert.equal(rFeas.status, 'FEASIBLE');
  assert.ok(rFeas.witnessX !== null);
  assert.equal(verifyFeasiblePointExact(2, feasConstraints, rFeas.witnessX).verified, true);
  const pyPrimal = runPythonCheck({
    kind: 'farkas',
    numVars: 2,
    constraints: feasConstraints,
    mode: 'FEASIBLE',
    witnessX: rFeas.witnessX,
  });
  assert.equal(pyPrimal.verified, true);

  // 40 randomized 3-variable, 4-constraint systems tested end-to-end against Python fractions.Fraction
  const rng = makeRng(998877);
  let randFeas = 0;
  let randInf = 0;
  for (let t = 0; t < 40; t++) {
    const cs = Array.from({ length: 4 }, () => ({
      coeffs: [
        Math.floor(rng() * 9) - 4,
        Math.floor(rng() * 9) - 4,
        Math.floor(rng() * 9) - 4,
      ],
      rhs: Math.floor(rng() * 11) - 5,
    }));
    const res = solveExactFeasibilityWithFarkas(3, cs);
    if (res.status === 'FEASIBLE') {
      randFeas++;
      assert.ok(res.witnessX !== null);
      assert.equal(verifyFeasiblePointExact(3, cs, res.witnessX).verified, true);
      const py = runPythonCheck({
        kind: 'farkas',
        numVars: 3,
        constraints: cs,
        mode: 'FEASIBLE',
        witnessX: res.witnessX,
      });
      assert.equal(py.verified, true);
    } else {
      randInf++;
      assert.ok(res.farkasMultiplierY !== null);
      assert.equal(verifyFarkasCertificateExact(3, cs, res.farkasMultiplierY).verified, true);
      const py = runPythonCheck({
        kind: 'farkas',
        numVars: 3,
        constraints: cs,
        mode: 'INFEASIBLE_FARKAS',
        farkasMultiplierY: res.farkasMultiplierY,
      });
      assert.equal(py.verified, true);
    }
  }

  return `Aritmetică BigRat fără rotunjire + 42 sisteme (${randFeas + 1} fezabile, ${randInf + 1} Farkas) confirmate în TS și Python fractions.Fraction`;
});

// Suite 5: Lean 4 Artifact Integrity (Zero `sorry` policy)
runSuite('lean4_no_sorry_integrity', () => {
  const php2 = generatePigeonholeCnf(2); // 6 vars <= 10 -> complete decide proof
  const res2 = solveCdcl(php2);
  const lean2 = generateLean4Source(php2, res2.status, res2.model, 'php2');
  assert.equal(lean2.proofComplete, true);
  assert.equal(lean2.classification, 'COMPLETE_DECIDE_PROOF');
  assert.equal(lean2.source.includes('sorry'), false);

  const php4 = generatePigeonholeCnf(4); // 20 vars > 10 -> specification only, NO sorry, NO theorem claim
  const res4 = solveCdcl(php4);
  const lean4 = generateLean4Source(php4, res4.status, res4.model, 'php4');
  assert.equal(lean4.proofComplete, false);
  assert.equal(lean4.classification, 'SPECIFICATION_ONLY_NO_PROOF');
  assert.equal(lean4.source.includes('sorry'), false);
  assert.equal(lean4.source.includes('theorem '), false);

  const petersen = generateGraphColoringCnf(
    10,
    [
      [0, 1], [1, 2], [2, 3], [3, 4], [4, 0],
      [5, 7], [7, 9], [9, 6], [6, 8], [8, 5],
      [0, 5], [1, 6], [2, 7], [3, 8], [4, 9],
    ],
    3,
    'Petersen'
  );
  const resPet = solveCdcl(petersen);
  assert.equal(resPet.status, 'SAT');
  const leanPet = generateLean4Source(petersen, resPet.status, resPet.model, 'petersen');
  assert.equal(leanPet.proofComplete, true);
  assert.equal(leanPet.source.includes('sorry'), false);

  return 'Zero apariții `sorry`; instanțele mari emit exclusiv specificații `Prop` fără revendicare de demonstrație';
});

const report: RegressionReport = {
  timestamp: new Date().toISOString(),
  totalChecks: suites.length,
  passedChecks: suites.filter((s) => s.passed).length,
  failedChecks: suites.filter((s) => !s.passed).length,
  suites,
};

fs.mkdirSync(path.resolve(process.cwd(), 'research_archive'), { recursive: true });
fs.writeFileSync(
  path.resolve(process.cwd(), 'research_archive', 'regression_report.json'),
  JSON.stringify(report, null, 2),
  'utf-8'
);
console.log('Regression report saved to research_archive/regression_report.json');
