import fs from 'fs';
import path from 'path';
import { execSync } from 'child_process';
import {
  runAutonomousResearchLab,
  validateOmxfDocument,
  XilonCanonicalRegistry,
} from '../src/core';

function getToolVer(cmd: string): string {
  try {
    return execSync(cmd, { encoding: 'utf-8', stdio: ['ignore', 'pipe', 'pipe'] }).trim().split('\n')[0];
  } catch {
    return 'unavailable';
  }
}

function main() {
  console.log('Running XILONAI Autonomous 10-Stage Scientific Research Laboratory...');
  const report = runAutonomousResearchLab({ resetCheckpoint: true });

  console.log(`Campaign ID: ${report.campaignId}`);
  console.log(
    `Lean 4 Engine Rules: verified=${report.lean4EngineRulesCheck?.verified} (${report.lean4EngineRulesCheck?.theoremNames.length ?? 0} theorems)`
  );
  console.log(
    `Lean 4 Research Theorems: verified=${report.lean4ResearchTheoremsCheck?.verified} (${report.lean4ResearchTheoremsCheck?.theoremNames.length ?? 0} theorems)`
  );
  console.log(`Formal Engines: E-Graph=${report.formalReasoningChecks?.egraphKummerDoublingEquivalent}, Groebner1=${report.formalReasoningChecks?.groebnerBrauerConstantOneInIdeal}, InductionLean=${report.formalReasoningChecks?.automatedInductionSum2i.lean4Verification.verified}`);
  console.log(`Erdős–Straus Mod 24 Coverage: ${report.multiDomainResults?.erdosStrausCoverings.coverageFraction}`);
  console.log(`Collatz 5x+1 Non-Trivial Cycles Discovered: ${report.multiDomainResults?.collatz5x1CycleDiscovery.nonTrivialIntegerCyclesFound.length ?? 0}`);
  console.log(`Ramsey & Schur Certified Bounds: ${report.multiDomainResults?.ramseyAndSchurCertifications.filter((r) => r.verifiedIndependently).length ?? 0}/${report.multiDomainResults?.ramseyAndSchurCertifications.length ?? 0}`);

  if (!report.omxfDocumentPath) {
    throw new Error('OMXF document path missing from full autonomous lab run.');
  }
  const omxfRaw = JSON.parse(fs.readFileSync(report.omxfDocumentPath, 'utf-8'));
  const omxfValidation = validateOmxfDocument(omxfRaw);
  console.log(`OMXF v1 Validation: valid=${omxfValidation.valid}, counts=${JSON.stringify(omxfValidation.counts)}`);

  // Update environment_manifest.json with latest Stage 5 counts & tools audit
  const archiveDir = path.resolve(process.cwd(), 'research_archive');
  const pkg = JSON.parse(fs.readFileSync(path.resolve(process.cwd(), 'package.json'), 'utf-8'));
  const bundle = XilonCanonicalRegistry.loadFromFile().exportBundle();
  const manifest = {
    generatedAt: new Date().toISOString(),
    platform: process.platform,
    arch: process.arch,
    nodeVersion: process.version,
    npmDependencies: pkg.dependencies,
    npmDevDependencies: pkg.devDependencies,
    externalSolversAndProvers: {
      cadical: getToolVer('cadical --version'),
      kissat: getToolVer('kissat --version'),
      z3: getToolVer('z3 --version'),
      lean: getToolVer('lean --version'),
      python3: getToolVer('python3 --version'),
      gpp: getToolVer('g++ --version | head -n 1'),
      dratTrim: getToolVer('which drat-trim'),
      lratCheck: getToolVer('which lrat-check'),
      cppVerifier: fs.existsSync(path.resolve(process.cwd(), 'scripts', 'cpp_verifier'))
        ? 'scripts/cpp_verifier (compiled)'
        : 'missing',
    },
    internationalToolsEvaluated: report.internationalToolsAudit?.sandboxSummary ?? null,
    universalLean4TheoremsVerified: report.scientificFindingsAudit.universalLean4TheoremsCount,
    omxfDocumentPath: 'research_archive/xilon_open_exchange_v1.json',
    omxfIntegritySha256: omxfRaw.integritySha256,
    canonicalBundleSummary: {
      bundleVersion: bundle.bundleVersion,
      problems: bundle.problems.length,
      graphs: bundle.graphs.length,
      symbolicExpressions: bundle.symbolicExpressions.length,
      lemmas: bundle.lemmas.length,
      conjectures: bundle.conjectures.length,
      certificates: bundle.certificates.length,
      proofTrees: bundle.proofTrees.length,
      experiments: bundle.experiments.length,
      parametricProofs: bundle.parametricProofs?.length || 0,
      transferCertificates: bundle.transferCertificates?.length || 0,
    },
  };
  fs.writeFileSync(path.join(archiveDir, 'environment_manifest.json'), JSON.stringify(manifest, null, 2), 'utf-8');
  console.log(`Markdown Scientific Report saved: ${report.markdownReportPath}`);
}

main();
