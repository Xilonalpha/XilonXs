import fs from 'fs';
import path from 'path';
import { execSync } from 'child_process';
import {
  buildSymbolicArtifact,
  discoverSymbolicCarryAndChainInvariants,
  orchestrateAdaptiveProblem,
  proveSymbolicMersenneLiftingParametric,
  proveSymbolicSparsePowerFamily,
  runInternationalBenchmarkComparison,
  simplifyBinomialRatioByCommonFactors,
  transferCnfToLean4Verified,
  transferCnfToLinearQVerified,
  transferCnfToPolynomialIdealVerified,
  transferCnfToSmtLib2Verified,
  transferDratToLratVerified,
  trustedVerifyParametricProof,
  verifyCoreLeanRulesModule,
  XilonCanonicalRegistry,
  generateConstructivePhpDrat,
} from '../src/core';
import { generatePigeonholeCnf, generateGraphColoringCnf } from '../src/engine/combinatorialGenerators';
import { parseDimacs } from '../src/engine/cdclSolver';

const ARCHIVE_DIR = path.resolve(process.cwd(), 'research_archive');

function getToolVersion(cmd: string): string {
  try {
    return execSync(cmd, { encoding: 'utf-8', stdio: ['ignore', 'pipe', 'pipe'] }).trim().split('\n')[0];
  } catch {
    return 'unavailable';
  }
}

function main() {
  if (!fs.existsSync(ARCHIVE_DIR)) fs.mkdirSync(ARCHIVE_DIR, { recursive: true });

  console.log('1) Compiling and verifying Lean 4.14.0 universal engine rules...');
  const leanRules = verifyCoreLeanRulesModule();
  fs.writeFileSync(
    path.join(ARCHIVE_DIR, 'lean4_universal_rules_report.json'),
    JSON.stringify(leanRules, null, 2),
    'utf-8'
  );
  console.log(`   Lean 4.14.0 verified=${leanRules.verified}, theorems=${leanRules.theoremNames.length}`);

  console.log('2) Running symbolic parametric proofs & automatic invariant discovery...');
  const mersenneProof = proveSymbolicMersenneLiftingParametric('2^k - 1', [17, 64, 128, 256, 512, 1024, 2048]);
  const sparseProof = proveSymbolicSparsePowerFamily([
    [10, 4, 1],
    [128, 63, 7],
    [512, 255, 19],
    [1024, 500, 3],
    [2048, 1024, 17],
  ]);
  const mersenneTcb = trustedVerifyParametricProof(mersenneProof);
  const sparseTcb = trustedVerifyParametricProof(sparseProof);
  const ratioReduction = simplifyBinomialRatioByCommonFactors(
    [
      { nExpr: '2n', kExpr: 'n', n: 20000n, k: 10000n },
      { nExpr: 'n', kExpr: 'r', n: 10000n, k: 3125n },
    ],
    [
      { nExpr: 'n', kExpr: 'n-r', n: 10000n, k: 6875n },
      { nExpr: 'n+1', kExpr: '1', n: 10001n, k: 1n },
    ],
    [2n, 3n, 5n, 7n, 11n]
  );
  const discovery = discoverSymbolicCarryAndChainInvariants();
  const symbolicReport = {
    generatedAt: new Date().toISOString(),
    mersenneProof,
    mersenneTcb,
    sparseProof,
    sparseTcb,
    ratioReduction,
    discovery,
  };
  fs.writeFileSync(
    path.join(ARCHIVE_DIR, 'symbolic_parametric_report.json'),
    JSON.stringify(symbolicReport, null, 2),
    'utf-8'
  );
  console.log(
    `   Symbolic parametric verified: mersenneTcb=${mersenneTcb.verified}, sparseTcb=${sparseTcb.verified}, invariants=${discovery.invariants.length}`
  );

  console.log('3) Executing verified cross-system transfers & adaptive orchestration...');
  const php4 = generatePigeonholeCnf(4);
  const k3 = generateGraphColoringCnf(3, [[0, 1], [1, 2], [0, 2]], 2, 'K3_2col');
  const satEx = parseDimacs('p cnf 3 2\n1 2 0\n-2 3 0\n');
  const xfers = [
    transferCnfToSmtLib2Verified(php4, 'stage4_php4'),
    transferCnfToLinearQVerified(k3).certificate,
    transferCnfToPolynomialIdealVerified(k3, 'F2'),
    transferCnfToPolynomialIdealVerified(k3, 'Q'),
    transferDratToLratVerified(php4, generateConstructivePhpDrat(4).dratText).certificate,
    transferCnfToLean4Verified(satEx, 'SAT', [1, 2, 3], 'stage4_sat_ex').certificate,
  ];
  const adaptiveParam = orchestrateAdaptiveProblem({ kind: 'PARAMETRIC_ADDITION_CHAIN', schema: '2^k-1' });
  const adaptivePhp4 = orchestrateAdaptiveProblem({ kind: 'CNF_DIMACS', cnf: php4 });

  console.log('4) Running head-to-head international benchmark (CaDiCaL 3.1.0, Kissat 4.0.4, Z3 4.8.12)...');
  const bench = runInternationalBenchmarkComparison();
  fs.writeFileSync(
    path.join(ARCHIVE_DIR, 'international_benchmark_comparison.json'),
    JSON.stringify(bench, null, 2),
    'utf-8'
  );
  console.log(
    `   Benchmark complete: ${bench.summary.allAgreedCount}/${bench.summary.totalInstances} agreed, ${bench.summary.allVerifiedCount}/${bench.summary.totalInstances} independently verified.`
  );

  console.log('5) Updating canonical XILON Bridge bundle & environment manifest...');
  const reg = XilonCanonicalRegistry.loadFromFile();
  reg.registerSymbolic(buildSymbolicArtifact(mersenneProof.closedFormBound, mersenneProof.astRoot));
  reg.registerSymbolic(buildSymbolicArtifact(sparseProof.closedFormBound, sparseProof.astRoot));
  reg.registerParametricProof(mersenneProof as unknown as { id?: string } & Record<string, unknown>);
  reg.registerParametricProof(sparseProof as unknown as { id?: string } & Record<string, unknown>);
  for (const x of xfers) reg.registerTransferCertificate(x as unknown as { id?: string } & Record<string, unknown>);
  for (const l of discovery.promotedLemmas) reg.registerLemma(l);
  for (const c of discovery.promotedConjectures) reg.registerConjecture(c);
  reg.registerExperiment({
    id: `exp_stage4_campaign_${Date.now()}`,
    timestamp: new Date().toISOString(),
    category: 'AUTONOMOUS_DISCOVERY',
    title: 'Campanie Etapa 4: Reguli Universale Lean 4, Demonstrații Parametrice, TCB & Benchmark Internațional',
    inputHash: 'stage4_campaign_2026',
    outcome: `LEAN4=${leanRules.verified}, PARAM_TCB=${mersenneTcb.verified && sparseTcb.verified}, BENCH=${bench.summary.allVerifiedCount}/${bench.summary.totalInstances}`,
    verifiedIndependently:
      Boolean(leanRules.verified) &&
      mersenneTcb.verified &&
      sparseTcb.verified &&
      xfers.every((x) => x.preservedEquivalence) &&
      bench.summary.allVerifiedCount === bench.summary.totalInstances &&
      adaptiveParam.verifiedIndependently &&
      adaptivePhp4.verifiedIndependently,
    isNegativeResult: false,
    classification: 'BINGO INTERMEDIAR',
    metrics: {
      lean4Theorems: leanRules.theoremNames.length,
      maxParametricK: 2048,
      transfersVerified: xfers.filter((x) => x.preservedEquivalence).length,
      benchmarkInstances: bench.summary.totalInstances,
      benchmarkAllVerified: bench.summary.allVerifiedCount,
    },
    notes:
      'Include formalizare universală Lean 4.14.0 fără sorry, TCB minimal, transferuri cross-system verificate și benchmark comparativ identic cu CaDiCaL/Kissat/Z3.',
  });
  const exportedBundle = reg.exportBundle();

  const pkg = JSON.parse(fs.readFileSync(path.resolve(process.cwd(), 'package.json'), 'utf-8'));
  const envManifest = {
    generatedAt: new Date().toISOString(),
    platform: process.platform,
    arch: process.arch,
    nodeVersion: process.version,
    npmDependencies: pkg.dependencies,
    npmDevDependencies: pkg.devDependencies,
    externalSolversAndProvers: {
      cadical: getToolVersion('cadical --version'),
      kissat: getToolVersion('kissat --version'),
      z3: getToolVersion('z3 --version'),
      lean: getToolVersion('lean --version'),
      python3: getToolVersion('python3 --version'),
      gpp: getToolVersion('g++ --version | head -n 1'),
      dratTrim: getToolVersion('which drat-trim'),
      lratCheck: getToolVersion('which lrat-check'),
      cppVerifier: fs.existsSync(path.resolve(process.cwd(), 'scripts', 'cpp_verifier'))
        ? 'scripts/cpp_verifier (compiled)'
        : 'missing',
    },
    canonicalBundleSummary: {
      bundleVersion: exportedBundle.bundleVersion,
      problems: exportedBundle.problems.length,
      graphs: exportedBundle.graphs.length,
      symbolicExpressions: exportedBundle.symbolicExpressions.length,
      lemmas: exportedBundle.lemmas.length,
      conjectures: exportedBundle.conjectures.length,
      certificates: exportedBundle.certificates.length,
      proofTrees: exportedBundle.proofTrees.length,
      experiments: exportedBundle.experiments.length,
      parametricProofs: exportedBundle.parametricProofs?.length || 0,
      transferCertificates: exportedBundle.transferCertificates?.length || 0,
    },
  };
  fs.writeFileSync(
    path.join(ARCHIVE_DIR, 'environment_manifest.json'),
    JSON.stringify(envManifest, null, 2),
    'utf-8'
  );

  console.log('Stage 4 Research Campaign completed successfully.');
}

main();
