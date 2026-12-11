import path from 'path';
import { runEtapa7DiscoveryCampaign } from '../src/core/etapa7DiscoveryCampaign';

function main() {
  const archiveDir = path.resolve(process.cwd(), 'research_archive');
  console.log('=== XILONAI — ETAPA 7: DESCOPERIRE MATEMATICĂ GENERALĂ & AUDIT COMPLET ===');
  const result = runEtapa7DiscoveryCampaign({ archiveDir });

  console.log(`Campanie ID: ${result.campaignId}`);
  console.log(`Clasificare: ${result.bingoClassification}`);
  console.log(
    `Lean 4 Audit: ${result.leanAudit.totalTheoremsAudited} teoreme (${result.leanAudit.centralTheoremsCount} centrale, ${result.leanAudit.helperLemmasCount} auxiliare), ${result.leanAudit.sorryCount} sorry, ${result.leanAudit.customAxiomCount} custom axioms, ${result.leanAudit.unresolvedDiscrepanciesCount} discrepanțe nerezolvate.`
  );
  console.log(
    `Sierpiński mod 278460: ${result.discovery.sierpinskiMod278460.coveredIn1Mod1260By15Rules}/${result.discovery.sierpinskiMod278460.coprimeClassesIn1Mod1260} din 1 mod 1260 (${result.discovery.sierpinskiMod278460.coverageOf1Mod1260Percent}%), ${result.discovery.sierpinskiMod278460.totalCoprimeCoveredMod278460}/${result.discovery.sierpinskiMod278460.totalCoprimeResiduesMod278460} total (${result.discovery.sierpinskiMod278460.totalCoprimeCoveragePercent}%), nucleu exact ${result.discovery.sierpinskiMod278460.uncoveredCoreCount} clase.`
  );
  console.log(
    `BSW & Z_m-Tseitin: ${result.discovery.bswZmGeneralization.graphFamilyStudies.length} familii grafuri verificate=${result.discovery.bswZmGeneralization.allGraphFamiliesVerified}, Farkas multi-linie=${result.discovery.bswZmGeneralization.allMultiRowFarkasVerified}.`
  );
  console.log(
    `SPDR ∀ k ≥ 0: k=0 BigInt exact (${result.discovery.spdrUniversal.exactK0Verification.additionCount} adunări, exces ${result.discovery.spdrUniversal.exactK0Verification.excessAboveScholz}), k=0..1000 mod 2^61-1=${result.discovery.spdrUniversal.modularVerificationRange.allFormulaAndModularChecksPassed}.`
  );
  console.log(
    `Audit Manuscrise: ${result.manuscriptAudit.manuscriptsPassed}/${result.manuscriptAudit.manuscriptsAudited} promovate, ${result.manuscriptAudit.totalLeanReferencesChecked} referințe Lean 4 verificate, ${result.manuscriptAudit.totalDiscrepancies} discrepanțe.`
  );
  console.log(`Raport generat: ${result.reportMdPath}`);
}

main();
