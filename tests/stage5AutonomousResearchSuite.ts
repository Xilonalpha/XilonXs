import assert from 'node:assert/strict';
import fs from 'node:fs';
import {
  analyzeBooleanFunctionComplexity,
  analyzeGeneralizedCollatzCycles,
  auditInternationalMathematicalTools,
  certifyRamseyAndSchurBounds,
  checkSymEquivalenceViaEGraph,
  computeGroebnerBasisQ,
  decidePresburger1Var,
  discoverErdosStrausResidueCoverings,
  discoverMinimalHypothesesForTseitinTheorem,
  eliminateVarFourierMotzkinQ,
  emitTptpFofForTseitinParityLemma,
  ExactRat,
  proveSummationByAutomatedInduction,
  runAutonomousResearchLab,
  searchExtremalGirth5Graphs,
  solveLinearRecurrenceExact,
  solveWithFailureAnalysisAndAdaptiveSwitching,
  TheoremDependencyGraph,
  validateOmxfDocument,
  verifyResearchTheoremsLeanModule,
} from '../src/core';
import { generateDisguisedXor3Cnf } from '../src/core/conjectureEngine';

function runStage5Suite() {
  let passed = 0;
  const check = (name: string, fn: () => void) => {
    fn();
    passed++;
    console.log(`  [PASS] ${name}`);
  };

  console.log('=== XILONAI Stage 5 Autonomous Research & Multi-Domain Verification Suite ===');

  check('Lean 4.14.0 universal research theorems compile with zero sorry/axiom', () => {
    const res = verifyResearchTheoremsLeanModule();
    assert.equal(res.executed, true);
    assert.equal(res.verified, true, res.details);
    assert.ok(res.theoremNames.includes('validChain_hamming_le_two_pow_nondoublings'));
    assert.ok(res.theoremNames.includes('tseitin_odd_charge_unsat_universal'));
    assert.ok(res.theoremNames.includes('erdos_straus_mod24_eq17_universal'));
  });

  check('E-Graph proves Kummer doubling equivalence & rejects non-equivalent expressions', () => {
    const eq = checkSymEquivalenceViaEGraph(
      {
        op: 'ADD',
        left: { op: 'HW', arg: { op: 'MUL', left: { op: 'CONST', val: 2 }, right: { op: 'VAR', name: 'a' } } },
        right: { op: 'CARRY', left: { op: 'VAR', name: 'a' }, right: { op: 'VAR', name: 'a' } },
      },
      {
        op: 'ADD',
        left: { op: 'HW', arg: { op: 'VAR', name: 'a' } },
        right: { op: 'HW', arg: { op: 'VAR', name: 'a' } },
      }
    );
    assert.equal(eq.equivalent, true);

    const neq = checkSymEquivalenceViaEGraph(
      { op: 'HW', arg: { op: 'VAR', name: 'a' } },
      { op: 'HW', arg: { op: 'VAR', name: 'b' } }
    );
    assert.equal(neq.equivalent, false);
  });

  check('Buchberger Gröbner Basis Q detects 1 in ideal vs consistent ideal', () => {
    const unsatGb = computeGroebnerBasisQ([
      [{ exp: [1, 1], coeff: ExactRat.of(1) }, { exp: [0, 0], coeff: ExactRat.of(-1) }],
      [{ exp: [1, 0], coeff: ExactRat.of(1) }, { exp: [0, 0], coeff: ExactRat.of(-2) }],
      [{ exp: [0, 1], coeff: ExactRat.of(1) }, { exp: [0, 0], coeff: ExactRat.of(-1) }],
    ]);
    assert.equal(unsatGb.constantOneInIdeal, true);

    const satGb = computeGroebnerBasisQ([
      [{ exp: [1, 0], coeff: ExactRat.of(1) }, { exp: [0, 1], coeff: ExactRat.of(-1) }],
    ]);
    assert.equal(satGb.constantOneInIdeal, false);
  });

  check('Fourier–Motzkin QE, Cooper Presburger decision, Linear Recurrence & Automated Lean 4 Induction', () => {
    const fm = eliminateVarFourierMotzkinQ(
      [
        { coeffs: [ExactRat.of(1), ExactRat.of(1)], rhs: ExactRat.of(3) },
        { coeffs: [ExactRat.of(-1), ExactRat.of(1)], rhs: ExactRat.of(-1) },
      ],
      0
    );
    assert.equal(fm.triviallyInfeasible, false);
    assert.equal(fm.resultingConstraints, 1);

    const presbOk = decidePresburger1Var(
      'EXISTS',
      [{ a: 1, b: -10 }, { a: -1, b: 100 }],
      [{ modulus: 7, c: 1, d: 3 }, { modulus: 5, c: 1, d: 0 }]
    );
    assert.equal(presbOk.holds, true);
    assert.equal(presbOk.witnessOrCounterexampleX, 25);

    const rec = solveLinearRecurrenceExact([1, 1, 2, 3, 5, 8, 13, 21, 34]);
    assert.equal(rec.found, true);
    assert.equal(rec.order, 2);
    assert.equal(rec.predictedNext, '55');

    const ind = proveSummationByAutomatedInduction(
      'sum_2i_test',
      [ExactRat.of(0), ExactRat.of(2)],
      [ExactRat.of(0), ExactRat.of(1), ExactRat.of(1)]
    );
    assert.equal(ind.baseCaseHolds, true);
    assert.equal(ind.inductiveStepDifferenceZero, true);
    assert.equal(ind.lean4Verification.verified, true);
  });

  check('Multi-domain: Erdős–Straus coverings, Ramsey/Schur DRAT, Extremal Girth>=5, Collatz 5x+1 & Boolean Circuits', () => {
    const es = discoverErdosStrausResidueCoverings(24);
    assert.ok(es.coveredResidues.length >= 18);

    const rs = certifyRamseyAndSchurBounds();
    assert.ok(rs.every((r) => r.verifiedIndependently));
    assert.equal(rs.find((r) => r.problem === 'Ramsey R(3,3; 5)')?.status, 'SAT');
    assert.equal(rs.find((r) => r.problem === 'Ramsey R(3,3; 6)')?.status, 'UNSAT');
    assert.equal(rs.find((r) => r.problem === 'Schur S(3; 13)')?.status, 'SAT');
    assert.equal(rs.find((r) => r.problem === 'Schur S(3; 14)')?.status, 'UNSAT');

    const g5 = searchExtremalGirth5Graphs(7);
    // Known ex(5; C3,C4) = 5 (C_5), ex(6; C3,C4) = 6, ex(7; C3,C4) = 8
    assert.equal(g5.find((x) => x.n === 5)?.exactMaxEdges, 5);
    assert.equal(g5.find((x) => x.n === 7)?.exactMaxEdges, 8);

    const c3 = analyzeGeneralizedCollatzCycles(3, 5);
    assert.equal(c3.nonTrivialIntegerCyclesFound.length, 0);

    const c5 = analyzeGeneralizedCollatzCycles(5, 5);
    assert.ok(c5.nonTrivialIntegerCyclesFound.length >= 1, '5x+1 must discover genuine non-trivial cycle');

    const par = analyzeBooleanFunctionComplexity(3, [0, 1, 1, 0, 1, 0, 0, 1]);
    assert.equal(par.anfDegreeF2, 1);
    assert.equal(par.isMonotone, false);
    assert.equal(par.markovMinNegationsRequired, 1);

    const xnor3 = analyzeBooleanFunctionComplexity(3, [1, 0, 0, 1, 0, 1, 1, 0]);
    assert.equal(xnor3.markovMinNegationsRequired, 2);

    const maj3 = analyzeBooleanFunctionComplexity(3, [0, 0, 0, 1, 0, 1, 1, 1]);
    assert.equal(maj3.isMonotone, true);
    assert.equal(maj3.markovMinNegationsRequired, 0);
  });

  check('Adaptive failure analysis switches CDCL->F2_GAUSS, avoids duplicate failure, and DAG detects cycles', () => {
    const dag = new TheoremDependencyGraph();
    const xor = generateDisguisedXor3Cnf(10, true).cnf;
    const r1 = solveWithFailureAnalysisAndAdaptiveSwitching(xor, dag, 3);
    assert.equal(r1.outcome, 'UNSAT');
    assert.equal(r1.winningStrategy, 'F2_GAUSSIAN_XOR');
    assert.equal(r1.attempts[0].succeeded, false);
    assert.ok(r1.attempts[0].missingIntermediateLemmaHint);

    // Re-running reuses verified DAG theorem with 0 attempts
    const r2 = solveWithFailureAnalysisAndAdaptiveSwitching(xor, dag, 3);
    assert.equal(r2.reusedCachedLemmaOrResult, true);

    // Cycle check
    dag.addNode({ id: 'A', kind: 'LEMMA', statement: 'A', domain: 'T', axiomsUsed: [], minimalHypotheses: [], verifiedBy: [], verified: true });
    dag.addNode({ id: 'B', kind: 'LEMMA', statement: 'B', domain: 'T', axiomsUsed: [], minimalHypotheses: [], verifiedBy: [], verified: true });
    dag.addEdge({ from: 'A', to: 'B', relation: 'PROVES' });
    assert.equal(dag.hasCycle(), false);
    dag.addEdge({ from: 'B', to: 'A', relation: 'PROVES' });
    assert.equal(dag.hasCycle(), true);

    const mh = discoverMinimalHypothesesForTseitinTheorem();
    assert.ok(mh.minimalNecessaryHypotheses.length >= 2);
  });

  check('International tools audit & TPTP FOF emission + Autonomous Lab Checkpoint/Resume & OMXF tampering rejection', () => {
    const audit = auditInternationalMathematicalTools();
    assert.ok(audit.sandboxSummary.totalEvaluated >= 12);
    assert.ok(audit.tools.find((t) => t.toolId === 'lean4')?.installed);
    assert.equal(audit.tools.find((t) => t.toolId === 'vampire')?.installed, false);
    assert.ok(emitTptpFofForTseitinParityLemma('test').includes('fof('));

    const report = runAutonomousResearchLab({ resetCheckpoint: true });
    assert.ok(report.lean4ResearchTheoremsCheck && report.lean4EngineRulesCheck && report.omxfDocumentPath);
    assert.equal(report.lean4ResearchTheoremsCheck.verified, true);
    assert.equal(report.lean4EngineRulesCheck.verified, true);

    // Resume from checkpoint -> 0 redundant phases re-run, resumedFromCheckpoint=true
    const resumed = runAutonomousResearchLab({ resetCheckpoint: false });
    assert.equal(resumed.resumedFromCheckpoint, true);

    // Validate OMXF file & adversarial tamper rejection
    const raw = JSON.parse(fs.readFileSync(report.omxfDocumentPath, 'utf-8'));
    assert.equal(validateOmxfDocument(raw).valid, true);
    const tampered = structuredClone(raw);
    tampered.theorems.push({ id: 'FAKE' });
    assert.equal(validateOmxfDocument(tampered).valid, false);
  });

  console.log(`\nStage 5 Autonomous Research Suite: ${passed}/${passed} checks PASSED.`);
}

runStage5Suite();
