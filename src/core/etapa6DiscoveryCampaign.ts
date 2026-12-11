import fs from 'fs';
import path from 'path';
import { runCompleteLeanTheoremAudit, type LeanFullAuditReport } from './leanTheoremAudit';
import {
  EIGHT_DIRECTIONS_TRIAGE,
  PRIMARY_LITERATURE_DEC_2026,
  type DirectionAssessment,
  type LiteratureSource2026,
} from './literatureAndDirections2026';
import {
  runAdditionChainsEtapa6Discovery,
  runExploratoryAuditsRemaining5,
  runProofComplexityEtapa6Discovery,
  runSierpinskiAndErdosStrausDiscovery,
  type AdditionChainEtapa6Result,
  type ProofComplexityEtapa6Result,
  type Remaining5DirectionsAudit,
  type SierpinskiErdosDiscoveryResult,
} from './discoverySearchesEtapa6';
import {
  buildOriginalityRegistryAndManuscripts,
  type GeneratedManuscriptFile,
  type OriginalityRegistryEntry,
  type ScientificOriginalityStatus,
} from './originalityRegistryAndManuscripts';
import { resealOmxfDocument } from './universalOpenExchangeFormat';

export interface FailedAttemptRecord {
  id: string;
  direction: string;
  hypothesisTested: string;
  whyFailedOrRejected: string;
  evidenceSummary: string;
  preservedArtifactRef: string;
}

export interface Etapa6CampaignResult {
  campaignId: string;
  timestamp: string;
  leanAudit: LeanFullAuditReport;
  literature2026: LiteratureSource2026[];
  directionsTriage: DirectionAssessment[];
  priority1SierpinskiErdos: SierpinskiErdosDiscoveryResult;
  priority2ProofComplexity: ProofComplexityEtapa6Result;
  priority3AdditionChains: AdditionChainEtapa6Result;
  remaining5DirectionsAudit: Remaining5DirectionsAudit;
  originalityRegistry: OriginalityRegistryEntry[];
  countsByOriginalityStatus: Record<ScientificOriginalityStatus, number>;
  manuscriptsGenerated: GeneratedManuscriptFile[];
  failedAndNegativeAttempts: FailedAttemptRecord[];
  checkpointPath: string;
  failedAttemptsPath: string;
  reportMdPath: string;
  reportJsonPath: string;
}

export function runEtapa6DiscoveryCampaign(options?: {
  archiveDir?: string;
}): Etapa6CampaignResult {
  const archiveDir = options?.archiveDir ?? path.resolve(process.cwd(), 'research_archive');
  fs.mkdirSync(archiveDir, { recursive: true });
  const checkpointPath = path.join(archiveDir, 'etapa6_checkpoint.json');
  const failedAttemptsPath = path.join(archiveDir, 'etapa6_failed_attempts.json');
  const reportMdPath = path.join(archiveDir, 'ETAPA6_SCIENTIFIC_REPORT.md');
  const reportJsonPath = path.join(archiveDir, 'ETAPA6_SCIENTIFIC_REPORT.json');

  const campaignId = `ETAPA6-${new Date().toISOString().replace(/[:.]/g, '-')}`;

  const saveCheckpoint = (phase: string, partial: Record<string, unknown>) => {
    fs.writeFileSync(
      checkpointPath,
      JSON.stringify({ campaignId, phase, updatedAt: new Date().toISOString(), ...partial }, null, 2),
      'utf-8'
    );
  };

  // Phase 1: Full Lean 4 Audit (all 46 prior theorems + 55 Etapa 6 theorems)
  const leanAudit = runCompleteLeanTheoremAudit({ includeEtapa6: true });
  saveCheckpoint('PHASE_1_LEAN_AUDIT_DONE', {
    totalTheoremsAudited: leanAudit.totalTheoremsAudited,
    sorryCount: leanAudit.sorryCount,
    customAxiomCount: leanAudit.customAxiomCount,
  });

  // Phase 2: Priority 1 (Sierpinski 5/n & Erdos-Straus 4/n)
  const priority1SierpinskiErdos = runSierpinskiAndErdosStrausDiscovery();
  saveCheckpoint('PHASE_2_PRIORITY_1_DONE', {
    mod1260Covered: priority1SierpinskiErdos.sierpinskiMod1260.coveredCoprimeCount,
    mod1260Coprime: priority1SierpinskiErdos.sierpinskiMod1260.coprimeResiduesCount,
  });

  // Phase 3: Priority 2 (Proof Complexity BSW + Z_m-Tseitin)
  const priority2ProofComplexity = runProofComplexityEtapa6Discovery();
  saveCheckpoint('PHASE_3_PRIORITY_2_DONE', {
    bswTopologiesChecked: priority2ProofComplexity.tseitinBswCutStudies.length,
    zmModuliChecked: priority2ProofComplexity.cyclicTseitinZmGeneralization.length,
  });

  // Phase 4: Priority 3 (Addition Chains Non-Star SPDR + Counterexample Boundary)
  const priority3AdditionChains = runAdditionChainsEtapa6Discovery();
  saveCheckpoint('PHASE_4_PRIORITY_3_DONE', {
    clift12509Valid: priority3AdditionChains.clift12509Analysis.valid,
    spdr12509FamilyCount: priority3AdditionChains.spdr12509Family.length,
  });

  // Phase 5: Exploratory & Negative Audits on Remaining 5 Directions
  const remaining5DirectionsAudit = runExploratoryAuditsRemaining5();

  // Phase 6: Originality Registry & Preliminary Manuscripts
  const { registry, countsByStatus, manuscripts } = buildOriginalityRegistryAndManuscripts({
    leanAudit,
    p1: priority1SierpinskiErdos,
    p2: priority2ProofComplexity,
    p3: priority3AdditionChains,
    rem5: remaining5DirectionsAudit,
    manuscriptsDir: path.join(archiveDir, 'manuscripts'),
  });

  // Phase 7: Archive Failed / Negative Attempts (strictly preserved for reproducibility)
  const failedAndNegativeAttempts: FailedAttemptRecord[] = [
    {
      id: 'FAIL-SIERP-01',
      direction: 'Sierpiński 5/n',
      hypothesisTested: 'Există o acoperire unitară R1 cu c = 4 (d = 1) sau cu p ∈ {11, 13, 17, 19, 31} pentru n ≡ 1 (mod 1260).',
      whyFailedOrRejected:
        'Respins matematic: pentru c = 4 și n ≡ 1 (mod 4), x = (n+4)/5 ≡ 1 (mod 4) ⇒ nx + 1 ≡ 2 (mod 4), deci 4 ∤ nx+1; iar pentru p ∈ {11,13,17,19,31}, simbolul Legendre (-5/p) = -1 exclude soluțiile congruenței pătratice n² ≡ -5 (mod p).',
      evidenceSummary: 'Verificat simbolic și explicit în `mordellQuadraticObstructions`.',
      preservedArtifactRef: 'src/core/discoverySearchesEtapa6.ts#runSierpinskiAndErdosStrausDiscovery',
    },
    {
      id: 'FAIL-LEAN-01',
      direction: 'Formalizare Lean 4 (45k+31 & Fin 1260)',
      hypothesisTested:
        'Regula R1 `45k+31` admite o singură expresie polinomială în `Nat` fără diviziune, iar `Fin 1260` poate fi decis direct prin `decide` liniar.',
      whyFailedOrRejected:
        'Eșuat la compilarea inițială: `45k²+71k+28` necesită diviziune exactă cu 4 (demonstrată fără diviziune prin spargerea în 4 cazuri `k % 4 ∈ {0,1,2,3}`), iar `decide` pe `Fin 1260` depășea `maxRecDepth` (remediat prin factorizarea `Fin 35 × Fin 36`).',
      evidenceSummary: 'Rezolvare completă în `lean/XilonaiEtapa6Theorems.lean` (Exit 0, 0 sorry).',
      preservedArtifactRef: 'lean/XilonaiEtapa6Theorems.lean',
    },
    {
      id: 'FAIL-AC-01',
      direction: 'Addition Chains (SPDR pe lanțuri ne-stea)',
      hypothesisTested:
        'Ridicarea Brauer ne-fuzionată (fără partajarea prefixului 2^u - 1) respectă automat marginea ≤ (n - 1) + r pentru orice lanț ne-stea valid.',
      whyFailedOrRejected:
        'Contraexemplu găsit: pe lanțul Clift n = 12509 ridicarea ne-fuzionată are +1 dublare exces (12509 > 12508), iar pe DAG-urile sintetice [1,2,3,4,5,8,9,13] (+3) și [1,2,4,5,8,10,11,21] (+1) suma deplasărilor ne-fuzionate depășește n - 1.',
      evidenceSummary: 'Demonstrează necesitatea condiției SPDR `sumList maxShifts ≤ n - 1`.',
      preservedArtifactRef: 'src/core/discoverySearchesEtapa6.ts#runAdditionChainsEtapa6Discovery',
    },
    {
      id: 'FAIL-COLLATZ-01',
      direction: 'Collatz generalizat ax + 1',
      hypothesisTested: 'Absența ciclurilor netriviale pentru a = 5, 7 analog cazului 3x + 1.',
      whyFailedOrRejected:
        'Contraexemplu netrivial găsit pentru 5x + 1 (cicluri pornind de la x₀ = 13 și x₀ = 17), confirmând diferența structurală față de 3x + 1 (0 cicluri netriviale detectate pentru ≤ 6 pași impari).',
      evidenceSummary: 'Rezultat exact al solverului de vectori de paritate în Q.',
      preservedArtifactRef: 'src/core/multiDomainResearch.ts#analyzeGeneralizedCollatzCycles',
    },
    {
      id: 'FAIL-TRIAGE-01',
      direction: 'Gilbreath / R(5,5) / ex(n≥35; {C3,C4})',
      hypothesisTested:
        'Posibilitatea depășirii limitelor mondiale 2026 (Colonna 1.5×10^15, R(5,5) ∈ [43,46], ex(35)) pe resurse locale într-o singură sesiune.',
      whyFailedOrRejected:
        'Triaj metodologic: gap-ul computațional de ordin 10^11× față de frontiera actuală face nerezonabilă alocarea priorității principale fără cluster HPC dedicat; păstrate ca verificări de audit reproductibil.',
      evidenceSummary: 'Documentat transparent în `literatureAndDirections2026.ts`.',
      preservedArtifactRef: 'src/core/literatureAndDirections2026.ts',
    },
  ];

  fs.writeFileSync(
    failedAttemptsPath,
    JSON.stringify({ campaignId, timestamp: new Date().toISOString(), failedAndNegativeAttempts }, null, 2),
    'utf-8'
  );

  const result: Etapa6CampaignResult = {
    campaignId,
    timestamp: new Date().toISOString(),
    leanAudit,
    literature2026: PRIMARY_LITERATURE_DEC_2026,
    directionsTriage: EIGHT_DIRECTIONS_TRIAGE,
    priority1SierpinskiErdos,
    priority2ProofComplexity,
    priority3AdditionChains,
    remaining5DirectionsAudit,
    originalityRegistry: registry,
    countsByOriginalityStatus: countsByStatus,
    manuscriptsGenerated: manuscripts,
    failedAndNegativeAttempts,
    checkpointPath,
    failedAttemptsPath,
    reportMdPath,
    reportJsonPath,
  };

  // Write consolidated JSON + Markdown Scientific Report
  fs.writeFileSync(reportJsonPath, JSON.stringify(result, null, 2), 'utf-8');

  const mdReport = `# XILONAI — RAPORT ȘTIINȚIFIC ETAPA 6 (CAMPANIE DE DESCOPERIRE ORIGINALĂ)

**ID Campanie:** \`${campaignId}\`  
**Dată Audit & Cercetare:** ${result.timestamp}  
**Mediu Verificat:** Lean \`${leanAudit.leanVersion}\` (fără Mathlib, \`Init\`-only), CaDiCaL 3.1.0, Kissat 4.0.4, Z3 4.8.12, drat-trim, lrat-check, C++17, Python 3.11.2.

---

## 1. Audit Integral al Celor ${leanAudit.prior46TheoremsCount} Teoreme Anterioare + ${leanAudit.etapa6NewTheoremsCount} Teoreme Noi Etapa 6
- **Total teoreme auditate cu \`#print axioms\`:** **${leanAudit.totalTheoremsAudited}**
- **Teoreme cu \`sorry\` / \`admit\`:** **${leanAudit.sorryCount}**
- **Teoreme cu axiome nestandard:** **${leanAudit.customAxiomCount}** (exclusiv axiome standard ale nucleului Lean 4: \`propext\`, \`Classical.choice\`, \`Quot.sound\`)
- **Discrepanțe semantice identificate și remediate onest în audit:**
${leanAudit.discrepanciesFoundInAudit
  .map(
    (d) =>
      `  - **${d.theorem} (${d.severity})**: *Revendicare anterioară:* ${d.previousClaim} | *Realitate formală:* ${d.actualLeanStatement} | *Remediere Etapa 6:* ${d.remediationInEtapa6}`
  )
  .join('\n')}

---

## 2. Triajul Celor 8 Direcții Deschise & Selecția Top 3 Priorități (Literatură Decembrie 2026)
| Prioritate | Direcție | Scor Potrivire | Statut | Justificare Matematică |
| :---: | :--- | :---: | :--- | :--- |
${EIGHT_DIRECTIONS_TRIAGE.map(
  (d) =>
    `| ${d.selectedAsPriority ? `**P${d.priorityRank}**` : 'Audit'} | ${d.name} | ${d.engineFitScore}/10 | ${d.selectedAsPriority ? 'SELECTATĂ' : 'Doar Audit'} | ${d.justification} |`
).join('\n')}

---

## 3. Rezultatele Principale pe Cele 3 Priorități
### Prioritatea 1 — Conjectura lui Sierpiński ($5/n$) & Erdős–Straus ($4/n$)
- **Acoperire Mod 1260:** **${priority1SierpinskiErdos.sierpinskiMod1260.coveredCoprimeCount}/${priority1SierpinskiErdos.sierpinskiMod1260.coprimeResiduesCount}** clase coprime acoperite (**${priority1SierpinskiErdos.sierpinskiMod1260.coprimeCoveragePercent}%**) prin doar **9 reguli polinomiale R1/R2**, formalizate universal cu pozitivitate strictă ($0 < x, y, z$) în \`XilonaiEtapa6.sierpinski_5n_complete_mod1260_reduction\`. Singura clasă coprimă rămasă neacoperită este $n \\equiv 1 \\pmod{1260}$.
- **Extensie & Obstrucții Pătratice Mod 278460:** Descoperite familiile noi \`145k+16\`, \`145k+71\` (din $n^2 \\equiv -5 \\pmod{29}$) și \`23940k+22681\` (R2 $w=4$); caracterizate obstrucțiile Legendre $(-5/p) = -1$ pentru $p \\in \\{11,13,17,19,31\\}$.
- **Upgrade Erdős–Straus:** \`erdos_straus_mod24_eq17_egyptian3\` garantează acum explicit $0 < x \\land 0 < y \\land 0 < z$.

### Prioritatea 2 — Proof Complexity: Invariant BSW & Tseitin Generalizat $\\mathbb{Z}_m$
- **Teorema Universală BSW (\`tseitin_subgraph_cut_parity_invariant\`):** Orice submulțime $S$ cu paritate impară a sarcinilor forțează paritate impară a tăieturii de frontieră $\\partial(S)$ pe orice graf fără bucle.
- **Tseitin peste $\\mathbb{Z}_m$ (\`cyclic_tseitin_nonzero_charge_unsat_universal\`):** Demonstrat în Lean 4 pentru $\\forall m \\ge 2$ și verificat exhaustiv pentru $m \\in \\{2,3,5,7\\}$ pe $C_4$, respectiv comparat cu CaDiCaL, Kissat și Gauss $\\mathbb{F}_2$ pe Ladder 6v, Circulant 8v și Twisted Chordal 10v/12v.

### Prioritatea 3 — Lanțuri de Adunare Ne-Stea: Criteriul SPDR
- **Lanț optim ne-stea $n = 12509$ (17 pași):** \`${priority3AdditionChains.clift12509Chain.join(' -> ')}\` (găsit prin C++ IDA* și verificat Kummer BigInt).
- **Ridicare SPDR fără deficit:** Partajarea prefixului la bifurcația $16 \\to \\{17, 32\\}$ reduce dublările de la $12509$ ($+1$) la **$12508 = n - 1$ ($0$ exces)** pentru întreaga familie infinită $12509 \\cdot 2^k$ (\`spdr_nonstar_12509_family\`).
- **Contraexemple de strângere:** Ridicările naive ne-fuzionate ale DAG-urilor \`[1,2,3,4,5,8,9,13]\` ($+3$) și \`[1,2,4,5,8,10,11,21]\` ($+1$) confirmă necesitatea ipotezei SPDR.

---

## 4. Registrul de Originalitate Științifică (5 Categorii) & Manuscrise
| ID | Contribuție | Categorie Originalitate | Manuscris Generat |
| :--- | :--- | :--- | :--- |
${registry
  .map(
    (e) =>
      `| ${e.id} | ${e.title} | \`${e.status}\` | ${e.manuscriptFilename ? `\`research_archive/manuscripts/${e.manuscriptFilename}\`` : '—'} |`
  )
  .join('\n')}

---

## 5. Rezultate Negative și Tentative Eșuate Arhivate (\`etapa6_failed_attempts.json\`)
${failedAndNegativeAttempts
  .map((f) => `- **${f.id} (${f.direction})**: ${f.hypothesisTested} → *Concluzie:* ${f.whyFailedOrRejected}`)
  .join('\n')}
`;

  fs.writeFileSync(reportMdPath, mdReport, 'utf-8');

  // Update OMXF v1 exchange bundle if present
  const omxfPath = path.join(archiveDir, 'xilon_open_exchange_v1.json');
  if (fs.existsSync(omxfPath)) {
    try {
      const existing = JSON.parse(fs.readFileSync(omxfPath, 'utf-8'));
      existing.etapa6DiscoveryExtension = {
        campaignId,
        timestamp: result.timestamp,
        totalLeanTheoremsVerified: leanAudit.totalTheoremsAudited,
        countsByOriginalityStatus: countsByStatus,
        manuscripts: manuscripts.map((m) => m.filename),
        priorityTheoremIds: registry.flatMap((r) => r.lean4Theorems),
      };
      const resealed = resealOmxfDocument(existing);
      fs.writeFileSync(omxfPath, JSON.stringify(resealed, null, 2), 'utf-8');
    } catch {
      // Keep non-fatal if existing OMXF is custom formatted
    }
  }

  saveCheckpoint('PHASE_7_COMPLETE', {
    totalTheoremsAudited: leanAudit.totalTheoremsAudited,
    manuscriptsCount: manuscripts.length,
    reportMdPath,
    reportJsonPath,
  });

  return result;
}
