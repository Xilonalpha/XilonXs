/**
 * XILONAI — ETAPA 9: DISCOVERY & CONSOLIDATION INVARIANT VERIFICATION SUITE
 * Verifies every mathematical, formal, autonomous, and artifact invariant of Etapa 9.
 * Usage: npx tsx tests/etapa9DiscoverySuite.ts
 */

import assert from 'assert';
import fs from 'fs';
import path from 'path';
import { runEtapa9ConsolidationCampaign } from '../src/core/etapa9ConsolidationCampaign';
import { validateOmxfDocument } from '../src/core/universalOpenExchangeFormat';

const report = runEtapa9ConsolidationCampaign();

// 1. Honest classification & Kernel independence
assert.strictEqual(report.classification, 'BINGO INTERMEDIAR');
assert.strictEqual(report.bingoMondialClaimed, false);
assert.strictEqual(report.kernelIndependenceConfirmed, true);

// 2. All independent audit bugs tracked & verified fixed
assert.ok(report.fixedBugsSummary.totalBugsTracked >= 7, 'Expected at least 7 fixed audit bug records');
assert.strictEqual(report.fixedBugsSummary.allFixedAndVerified, true);

// 3. Massive adversarial suite passed 100%
assert.strictEqual(report.massiveAdversarialTestsSummary.present, true);
assert.strictEqual(report.massiveAdversarialTestsSummary.allPassed, true);
assert.ok(report.massiveAdversarialTestsSummary.totalSubsystems >= 12);
assert.ok(report.massiveAdversarialTestsSummary.totalChecks >= 600);

// 4. Exhaustive individual Lean 4 `#print axioms` audit across ALL 6 files (311 public / 57 central)
assert.strictEqual(report.leanIndividualAxiomsSummary.totalFiles, 6);
assert.strictEqual(report.leanIndividualAxiomsSummary.allFilesCompiledCleanly, true);
assert.strictEqual(report.leanIndividualAxiomsSummary.prior288TheoremsVerified, true);
assert.strictEqual(report.leanIndividualAxiomsSummary.totalPublicTheorems, 311);
assert.strictEqual(report.leanIndividualAxiomsSummary.centralTheoremsCount, 57);
assert.strictEqual(report.leanIndividualAxiomsSummary.priorCentralTheoremsCount, 41);
assert.strictEqual(report.leanIndividualAxiomsSummary.etapa9CentralTheoremsCount, 16);
assert.strictEqual(report.leanIndividualAxiomsSummary.totalSorryAxFound, 0);
assert.strictEqual(report.leanIndividualAxiomsSummary.totalCustomAxiomsFound, 0);
assert.strictEqual(report.leanIndividualAxiomsSummary.allIndividualAxiomChecksStandardOnly, true);

// 5. Exact PHP ER-DRAT Θ(n^4) steps & Θ(n^3) extension variables closed-form match
for (const row of report.phpExactComplexityVerification.sampleTable) {
  assert.strictEqual(row.exactMatch, true, `PHP closed form mismatch at n=${row.n}`);
}

// 6. Genuine adaptive research loop: auto-retraction, Core42 mod9 family, Erdős #1113, DAG cache security
assert.ok(report.autonomousResearchSummary.hypothesesInvestigated >= 5);
assert.ok(report.autonomousResearchSummary.provedInLean4Count >= 2);
assert.ok(report.autonomousResearchSummary.autoRetractedByCounterexampleCount >= 2);
assert.ok(report.autonomousResearchSummary.failedAttemptsRecorded >= 3);
assert.ok(report.autonomousResearchSummary.core42CoveredByNewMod9Eq4Family > 0);
assert.strictEqual(report.autonomousResearchSummary.core42TotalSmallestPrimes, 42);
assert.strictEqual(report.autonomousResearchSummary.dagCacheReuseReverified, true);
assert.strictEqual(report.autonomousResearchSummary.dagCorruptedCacheAutoRetracted, true);

// 7. All 11 manuscripts audited with 0 discrepancies
assert.strictEqual(report.manuscriptAuditSummary.totalManuscriptsAudited, 11);
assert.strictEqual(report.manuscriptAuditSummary.passedManuscripts, 11);
assert.strictEqual(report.manuscriptAuditSummary.totalDiscrepancies, 0);

// 8. Verified primary bibliography & zero fabricated citations
assert.ok(report.bibliographySummary.totalVerifiedEntries >= 15);
assert.strictEqual(report.bibliographySummary.fabricatedCitationsCount, 0);

// 9. OMXF v1 integrity & mandatory files present on disk
assert.strictEqual(report.omxfIntegrity.valid, true);
const omxfRaw = JSON.parse(
  fs.readFileSync(path.resolve(process.cwd(), 'research_archive/xilon_open_exchange_v1.json'), 'utf-8')
);
assert.strictEqual(validateOmxfDocument(omxfRaw).valid, true);

const requiredFiles = [
  'research_archive/etapa9_fixed_bugs_registry.json',
  'research_archive/etapa9_massive_test_results.json',
  'research_archive/etapa9_lean_individual_axioms_audit.json',
  'research_archive/etapa9_failed_attempts.json',
  'research_archive/etapa9_bibliography_verified.json',
  'research_archive/etapa9_manuscript_audit.json',
  'research_archive/sierpinski_core42_all42_solutions.json',
  'research_archive/sierpinski_mod278460_rule_certificates.json',
  'research_archive/sierpinski_laurent_and_families_report.json',
  'research_archive/ETAPA9_VS_ETAPA8_DIFF_REPORT.md',
  'research_archive/ETAPA9_VS_ETAPA8_DIFF_REPORT.json',
  'research_archive/manuscripts/manuscript_10_etapa9_sierpinski_zk_obstructions_and_audit.md',
  'research_archive/manuscripts/manuscript_11_etapa9_proof_complexity_pc_fourier_and_autonomous_lab.md',
  'research_archive/ETAPA9_SCIENTIFIC_REPORT.md',
  'research_archive/ETAPA9_SCIENTIFIC_REPORT.json',
];
for (const rel of requiredFiles) {
  assert.ok(fs.existsSync(path.resolve(process.cwd(), rel)), `Missing required Etapa 9 file: ${rel}`);
}

console.log('ETAPA9_DISCOVERY_SUITE_OK', {
  publicLeanTheorems: report.leanIndividualAxiomsSummary.totalPublicTheorems,
  centralLeanTheorems: report.leanIndividualAxiomsSummary.centralTheoremsCount,
  massiveChecksPassed: `${report.massiveAdversarialTestsSummary.passedChecks}/${report.massiveAdversarialTestsSummary.totalChecks}`,
  manuscriptsPassed: `${report.manuscriptAuditSummary.passedManuscripts}/${report.manuscriptAuditSummary.totalManuscriptsAudited}`,
  autoRetractedHypotheses: report.autonomousResearchSummary.autoRetractedByCounterexampleCount,
  core42Mod9Eq4Hits: `${report.autonomousResearchSummary.core42CoveredByNewMod9Eq4Family}/42`,
  classification: report.classification,
});
