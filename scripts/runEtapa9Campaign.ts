/**
 * Executable runner for XILONAI — ETAPA 9 Consolidation & Original Research Campaign.
 * Usage: npx tsx scripts/runEtapa9Campaign.ts
 */

import { runEtapa9ConsolidationCampaign } from '../src/core/etapa9ConsolidationCampaign';

const report = runEtapa9ConsolidationCampaign();
console.log(
  JSON.stringify(
    {
      stage: report.stage,
      classification: report.classification,
      bingoMondialClaimed: report.bingoMondialClaimed,
      fixedBugs: report.fixedBugsSummary,
      massiveTests: report.massiveAdversarialTestsSummary,
      leanAudit: report.leanIndividualAxiomsSummary,
      autonomousResearch: report.autonomousResearchSummary,
      phpExactComplexityOk: report.phpExactComplexityVerification.sampleTable.every((r) => r.exactMatch),
      manuscripts: {
        total: report.manuscriptAuditSummary.totalManuscriptsAudited,
        passed: report.manuscriptAuditSummary.passedManuscripts,
        discrepancies: report.manuscriptAuditSummary.totalDiscrepancies,
      },
      bibliography: report.bibliographySummary,
      omxf: report.omxfIntegrity,
    },
    null,
    2
  )
);
