import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {
  createIncrementalSession,
  discoverSymbolicCarryAndChainInvariants,
  generateConstructivePhpDrat,
  orchestrateAdaptiveProblem,
  proveSymbolicMersenneLiftingParametric,
  proveSymbolicSparsePowerFamily,
  simplifyBinomialRatioByCommonFactors,
  stepIncrementalSession,
  transferCnfToLean4Verified,
  transferCnfToLinearQVerified,
  transferCnfToPolynomialIdealVerified,
  transferCnfToSmtLib2Verified,
  transferDratToLratVerified,
  trustedVerifyAdditionChainBigInt,
  trustedVerifyIncrementalProofTree,
  trustedVerifyParametricProof,
  verifyCoreLeanRulesModule,
  XilonCanonicalRegistry,
  buildCanonicalGraphArtifact,
  buildSymbolicArtifact,
} from '../src/core';
import { parseDimacs } from '../src/engine/cdclSolver';
import { generateGraphColoringCnf, generatePigeonholeCnf } from '../src/engine/combinatorialGenerators';
import { generateDisguisedXor3Cnf } from '../src/core/conjectureEngine';
import { generateOrderingPrincipleCnf } from '../src/core/proofComplexityComparator';

function runStage4OriginalityTests() {
  let passed = 0;
  const check = (name: string, fn: () => void) => {
    fn();
    passed++;
    console.log(`  [PASS] ${name}`);
  };

  console.log('=== XILONAI Stage 4 Originality, Lean 4 Universal Rules & TCB Test Suite ===');

  // 1. Universal Lean 4.14.0 rules compilation
  check('Lean 4.14.0 universal engine rules compile with zero sorry/axiom', () => {
    const res = verifyCoreLeanRulesModule();
    assert.equal(res.executed, true);
    assert.equal(res.verified, true, `Lean failed: ${res.details}`);
    assert.ok(res.theoremNames.length >= 11, `Expected >= 11 universal theorems, got ${res.theoremNames.length}`);
  });

  // 2. Symbolic parametric proofs (unbounded exponents up to k = 2048)
  const mersenneCert = proveSymbolicMersenneLiftingParametric('2^k - 1', [17, 64, 256, 1024, 2048]);
  const sparseCert = proveSymbolicSparsePowerFamily([
    [10, 4, 1],
    [128, 63, 7],
    [1024, 500, 3],
    [2048, 1024, 17],
  ]);
  check('Mersenne candidate: finite checks up to k=2048 without universal promotion', () => {
    assert.equal(mersenneCert.unbounded, true);
    assert.equal(mersenneCert.verifiedByRules, false);
    assert.equal(mersenneCert.lean4UniversalRulesVerified, true);
    assert.equal(mersenneCert.finiteChecksOnly, true);
    assert.equal(mersenneCert.epistemicStatus, 'PROOF_CANDIDATE');
    const tcb = trustedVerifyParametricProof(mersenneCert);
    assert.equal(tcb.verified, true, tcb.details);
  });

  check('Sparse 3-power candidate: finite checks without universal promotion', () => {
    assert.equal(sparseCert.verifiedByRules, false);
    assert.equal(sparseCert.lean4UniversalRulesVerified, true);
    assert.equal(sparseCert.finiteChecksOnly, true);
    assert.equal(sparseCert.epistemicStatus, 'PROOF_CANDIDATE');
    const tcb = trustedVerifyParametricProof(sparseCert);
    assert.equal(tcb.verified, true, tcb.details);
  });

  // 3. Adversarial negative TCB checks on parametric proofs
  check('Adversarial TCB rejects tampered specialization (m + d != k)', () => {
    const tampered = structuredClone(mersenneCert);
    tampered.spotChecksBigInt[0].specialization.m = '999';
    const res = trustedVerifyParametricProof(tampered);
    assert.equal(res.verified, false);
  });

  check('Adversarial TCB rejects unknown Lean 4 rule reference', () => {
    const tampered = structuredClone(sparseCert);
    tampered.steps[0].lean4RuleRef = 'unproven_axiom_sorry';
    const res = trustedVerifyParametricProof(tampered);
    assert.equal(res.verified, false);
  });

  // 4. Binomial ratio common-factor cancellation & carry invariant discovery
  check('Binomial ratio common-factor symmetry cancellation & p-adic Kummer balance', () => {
    const res = simplifyBinomialRatioByCommonFactors(
      [
        { nExpr: '2n', kExpr: 'n', n: 2000n, k: 1000n },
        { nExpr: 'n', kExpr: 'r', n: 1000n, k: 300n },
      ],
      [
        { nExpr: 'n', kExpr: 'n-r', n: 1000n, k: 700n },
        { nExpr: 'n+1', kExpr: '1', n: 1001n, k: 1n },
      ]
    );
    assert.equal(res.commonFactorsCancelled, 1);
    assert.equal(res.reducedNumeratorCount, 1);
    assert.equal(res.reducedDenominatorCount, 1);
    assert.equal(res.padicCarryBalanceByPrime['2'].exactLegendreMatch, true);
  });

  check('Automatic carry & addition-chain invariant discovery finds Lean-verified laws + refutes H<=2s', () => {
    const disc = discoverSymbolicCarryAndChainInvariants();
    assert.ok(disc.invariants.some((i) => i.id === 'INV-KUMMER-CARRY-LAW' && i.provenUniversallyInLean4));
    assert.ok(disc.invariants.some((i) => i.id === 'INV-NAIVE-LINEAR-2S-REFUTED' && i.counterexamplesFound > 0));
    assert.ok(disc.promotedLemmas.length >= 2);
  });

  // 5. Minimal TCB addition chain positive + adversarial negative
  check('TCB verifies BigInt addition chain and rejects non-sum tampering', () => {
    const ok = trustedVerifyAdditionChainBigInt(['1', '2', '3', '6', '12', '15', '30', '60', '61']);
    assert.equal(ok.verified, true);
    const bad = trustedVerifyAdditionChainBigInt(['1', '2', '3', '7']);
    assert.equal(bad.verified, false);
  });

  // 6. Incremental proof tree TCB positive + 3 adversarial negative tests
  const php3 = generatePigeonholeCnf(3);
  let tree = createIncrementalSession(php3, `tcb_test_${Date.now()}`);
  for (let i = 0; i < 40 && tree.status === 'IN_PROGRESS'; i++) {
    tree = stepIncrementalSession(php3, tree, { maxNodesToProcess: 2, conflictBudgetPerNode: 500 });
  }
  assert.equal(tree.status, 'UNSAT', 'PHP_3 incremental tree must finish UNSAT');

  check('TCB verifies complete incremental proof tree DAG + global RUP', () => {
    const res = trustedVerifyIncrementalProofTree(php3, tree);
    assert.equal(res.verified, true, res.details);
  });

  check('Adversarial TCB rejects cyclic incremental proof tree DAG', () => {
    const cyclic = structuredClone(tree);
    const leafId = Object.keys(cyclic.nodes).find((id) => cyclic.nodes[id].childrenIds.length === 0)!;
    cyclic.nodes[leafId].childrenIds = [cyclic.rootId, cyclic.rootId];
    const res = trustedVerifyIncrementalProofTree(php3, cyclic);
    assert.equal(res.verified, false);
  });

  check('Adversarial TCB rejects tampered global RUP steps (missing empty clause)', () => {
    const truncated = structuredClone(tree);
    truncated.globalRupSteps = truncated.globalRupSteps.slice(0, -1);
    const res = trustedVerifyIncrementalProofTree(php3, truncated);
    assert.equal(res.verified, false);
  });

  check('Adversarial TCB rejects leaf with wrong assumption negation tail', () => {
    const badLeaf = structuredClone(tree);
    const closedLeaf = Object.values(badLeaf.nodes).find(
      (n) => n.childrenIds.length === 0 && n.status === 'CERTIFIED_UNSAT' && n.rupSteps.length > 0
    )!;
    closedLeaf.rupSteps[closedLeaf.rupSteps.length - 1] = '99999 0';
    const res = trustedVerifyIncrementalProofTree(php3, badLeaf);
    assert.equal(res.verified, false);
  });

  // 7. Verified cross-system transfers
  check('All 5 cross-system transfers verify equivalence independently', () => {
    const k3 = generateGraphColoringCnf(
      3,
      [[0, 1], [1, 2], [0, 2]],
      2,
      'K3_2col'
    );
    const satSimple = parseDimacs('p cnf 3 2\n1 2 0\n-1 3 0\n');
    const dratPhp3 = generateConstructivePhpDrat(3).dratText;

    const smt = transferCnfToSmtLib2Verified(php3, 'xfer_php3');
    const linq = transferCnfToLinearQVerified(k3);
    const pcf2 = transferCnfToPolynomialIdealVerified(k3, 'F2');
    const pcq = transferCnfToPolynomialIdealVerified(k3, 'Q');
    const dratLrat = transferDratToLratVerified(php3, dratPhp3);
    const leanSat = transferCnfToLean4Verified(satSimple, 'SAT', [1, 2, 3], 'xfer_sat');

    assert.equal(smt.preservedEquivalence, true, JSON.stringify(smt.checks));
    assert.equal(linq.certificate.preservedEquivalence, true, JSON.stringify(linq.certificate.checks));
    assert.equal(pcf2.preservedEquivalence, true);
    assert.equal(pcq.preservedEquivalence, true);
    assert.equal(dratLrat.certificate.preservedEquivalence, true, JSON.stringify(dratLrat.certificate.checks));
    assert.equal(leanSat.certificate.preservedEquivalence, true, JSON.stringify(leanSat.certificate.checks));
  });

  // 8. Adaptive orchestrator across 5 heterogeneous families
  check('Adaptive orchestrator routes heterogeneous problems to optimal verified solvers', () => {
    const paramRes = orchestrateAdaptiveProblem({ kind: 'PARAMETRIC_ADDITION_CHAIN', schema: '2^k-1' });
    assert.equal(paramRes.selectedParadigm, 'SYMBOLIC_PARAMETRIC_BIGINT');
    assert.equal(paramRes.verifiedIndependently, false);
    assert.equal(paramRes.outcome, 'INCONCLUSIVE');

    const xorRes = orchestrateAdaptiveProblem({ kind: 'CNF_DIMACS', cnf: generateDisguisedXor3Cnf(8, true).cnf });
    assert.equal(xorRes.selectedParadigm, 'EXACT_ALGEBRA_F2_GAUSS');
    assert.equal(xorRes.outcome, 'UNSAT');
    assert.equal(xorRes.verifiedIndependently, true);

    const phpRes = orchestrateAdaptiveProblem({ kind: 'CNF_DIMACS', cnf: generatePigeonholeCnf(4) });
    assert.equal(phpRes.selectedParadigm, 'CONSTRUCTIVE_ER_DRAT_LRAT');
    assert.equal(phpRes.outcome, 'UNSAT');
    assert.equal(phpRes.verifiedIndependently, true);

    const opRes = orchestrateAdaptiveProblem({ kind: 'CNF_DIMACS', cnf: generateOrderingPrincipleCnf(4) });
    assert.equal(opRes.outcome, 'UNSAT');
    assert.equal(opRes.verifiedIndependently, true);

    const compactSat = orchestrateAdaptiveProblem({
      kind: 'CNF_DIMACS',
      cnf: parseDimacs('p cnf 4 3\n1 2 0\n-2 3 0\n3 4 0\n'),
    });
    assert.equal(compactSat.outcome, 'SAT');
    assert.equal(compactSat.verifiedIndependently, true);
  });

  // 9. XILON Bridge canonical registry export/import + deduplication check
  check('XilonCanonicalRegistry full round-trip preserves all entity types and deduplicates 100%', () => {
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'xilon_reg_'));
    try {
      const reg1 = new XilonCanonicalRegistry();
      const g = buildCanonicalGraphArtifact(4, [[2, 0], [0, 1], [1, 3]]);
      const sym = buildSymbolicArtifact('2^k - 1', mersenneCert.astRoot);
      const disc = discoverSymbolicCarryAndChainInvariants();
      const smtXfer = transferCnfToSmtLib2Verified(php3, 'reg_test');

      reg1.registerGraph(g);
      reg1.registerSymbolic(sym);
      for (const l of disc.promotedLemmas) reg1.registerLemma(l);
      for (const c of disc.promotedConjectures) reg1.registerConjecture(c);
      reg1.registerProofTree(tree);
      reg1.registerParametricProof(mersenneCert as unknown as { id?: string } & Record<string, unknown>);
      reg1.registerTransferCertificate(smtXfer as unknown as { id?: string } & Record<string, unknown>);

      const bundlePath = path.join(tmpDir, 'bundle.json');
      const exported = reg1.exportBundle(bundlePath);

      const reg2 = XilonCanonicalRegistry.loadFromFile(bundlePath);
      const dupRun = reg2.importBundle(exported);
      assert.equal(dupRun.importedTotal, 0, 'Second import of identical bundle must import 0 new items');
      assert.ok(dupRun.deduplicatedSkipped >= 6, 'Deduplication counter must count all skipped duplicates');
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  console.log(`\nStage 4 Originality & TCB Suite: ${passed}/${passed} checks PASSED.`);
  return { totalChecks: passed, passedChecks: passed };
}

runStage4OriginalityTests();
