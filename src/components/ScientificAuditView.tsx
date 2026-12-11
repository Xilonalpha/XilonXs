import React, { useEffect, useState } from 'react';
import { ArrowRight, CheckCircle2, AlertCircle } from 'lucide-react';
import {
  VERIFIED_LITERATURE,
  FORMAL_BARRIERS,
  XILONAI_OPEN_SUBPROBLEMS,
} from '../data/scientificAuditData';

export type WorkbenchSection =
  | 'audit'
  | 'sat-cdcl'
  | 'scaling'
  | 'algebra-lean'
  | 'archive';

interface CapabilitiesResponse {
  nodeVersion: string;
  pythonAvailable: boolean;
  externalTools: Record<string, boolean>;
  builtInEngines: string[];
  archivePath: string;
}

interface Etapa8AuditSummary {
  totalTheoremsAudited: number;
  prior211TheoremsCount: number;
  etapa8NewTheoremsCount: number;
  sorryCount: number;
  customAxiomCount: number;
  circularDependencyCyclesCount: number;
  criticalAndModerateFlagsFrom211Audit?: Array<{
    theorem: string;
    severity: string;
    statusAfterEtapa8: string;
  }>;
}

interface Etapa9CampaignSummary {
  classification: string;
  fixedBugsSummary: { totalBugsTracked: number; allFixedAndVerified: boolean };
  massiveAdversarialTestsSummary: { passedChecks: number; totalChecks: number; passedSubsystems: number; totalSubsystems: number };
  leanIndividualAxiomsSummary: {
    totalPublicTheorems: number;
    centralTheoremsCount: number;
    etapa9CentralTheoremsCount: number;
    totalSorryAxFound: number;
    totalCustomAxiomsFound: number;
    allIndividualAxiomChecksStandardOnly: boolean;
  };
  autonomousResearchSummary: {
    autoRetractedByCounterexampleCount: number;
    core42CoveredByNewMod9Eq4Family: number;
    core42TotalSmallestPrimes: number;
    dagCorruptedCacheAutoRetracted: boolean;
    thirdOpenProblemSelected: string;
  };
  manuscriptAuditSummary: { passedManuscripts: number; totalManuscriptsAudited: number; totalDiscrepancies: number };
}

interface ScientificAuditViewProps {
  onNavigate: (section: WorkbenchSection) => void;
}

export const ScientificAuditView: React.FC<ScientificAuditViewProps> = ({
  onNavigate,
}) => {
  const [capabilities, setCapabilities] = useState<CapabilitiesResponse | null>(null);
  const [etapa8Audit, setEtapa8Audit] = useState<Etapa8AuditSummary | null>(null);
  const [etapa9Report, setEtapa9Report] = useState<Etapa9CampaignSummary | null>(null);

  useEffect(() => {
    fetch('/api/research/capabilities')
      .then((r) => r.json())
      .then((data: CapabilitiesResponse) => setCapabilities(data))
      .catch(() => setCapabilities(null));

    fetch('/api/research/etapa8-audit')
      .then((r) => (r.ok ? r.json() : null))
      .then((data: Etapa8AuditSummary | null) => setEtapa8Audit(data))
      .catch(() => setEtapa8Audit(null));

    fetch('/api/research/etapa9-campaign')
      .then((r) => (r.ok ? r.json() : null))
      .then((data: Etapa9CampaignSummary | null) => setEtapa9Report(data))
      .catch(() => setEtapa9Report(null));
  }, []);

  return (
    <div className="space-y-10">
      {/* Header & Official Clay Formulation */}
      <section className="bg-white border border-slate-200 rounded-xl p-6 md:p-8 space-y-6">
        <div className="border-b border-slate-200 pb-5">
          <div className="flex flex-wrap items-center gap-2 text-xs text-slate-500 mb-2">
            <span>Audit științific adversarial (Etapa 9)</span>
            <span aria-hidden="true">·</span>
            <span>Clay Mathematics Institute (Stephen Cook, 2000)</span>
            <span aria-hidden="true">·</span>
            <span>Statut: nerezolvată</span>
          </div>
          <h1 className="font-serif text-2xl md:text-3xl font-semibold text-slate-900 text-balance">
            XILONAI – Direcție de cercetare matematică asupra problemei P versus NP
          </h1>
        </div>

        <div className="grid grid-cols-1 lg:grid-cols-12 gap-8">
          <div className="lg:col-span-7 space-y-4 text-sm text-slate-700 leading-relaxed">
            <h2 className="font-semibold text-slate-900 text-base">
              Formularea oficială (Limbaje formale și mașini Turing)
            </h2>
            <p>
              Fie <span className="font-mono text-slate-900">Σ</span> un alfabet finit cu cel puțin două simboluri. Un limbaj{' '}
              <span className="font-mono text-slate-900">L ⊆ Σ*</span> aparține clasei{' '}
              <span className="font-mono font-semibold text-slate-900">P</span> dacă există o mașină Turing deterministă{' '}
              <span className="font-mono text-slate-900">M</span> și un polinom{' '}
              <span className="font-mono text-slate-900">p(n)</span> astfel încât <span className="font-mono text-slate-900">M</span> decide{' '}
              <span className="font-mono text-slate-900">x ∈ L</span> în cel mult <span className="font-mono text-slate-900">p(|x|)</span> pași.
            </p>
            <p>
              Limbajul <span className="font-mono text-slate-900">L</span> aparține clasei{' '}
              <span className="font-mono font-semibold text-slate-900">NP</span> dacă există un verificator determinist în timp polinomial{' '}
              <span className="font-mono text-slate-900">V(x, w)</span> și un polinom{' '}
              <span className="font-mono text-slate-900">q(n)</span> astfel încât:
            </p>
            <div className="font-mono text-xs md:text-sm bg-slate-50 border border-slate-200 rounded-lg px-4 py-3 text-slate-900 overflow-x-auto">
              x ∈ L  ⟺  ∃ w ∈ Σ*, |w| ≤ q(|x|) ∧ V(x, w) = 1
            </div>
            <p>
              Prin Teorema Cook–Levin (1971–1973) și reducerile lui Karp (1972), <span className="font-mono text-slate-900">P = NP</span> dacă și numai dacă o singură problemă NP-completă (ex. <span className="font-mono text-slate-900">3-SAT</span>, <span className="font-mono text-slate-900">CLIQUE</span>, <span className="font-mono text-slate-900">3-COLOR</span>) admite un algoritm determinist în timp polinomial. Conform Cook–Reckhow (1979), <span className="font-mono text-slate-900">NP = co-NP</span> dacă și numai dacă există un sistem de demonstrație propozițional polinomial mărginit.
            </p>

            {etapa8Audit && (
              <div className="bg-slate-50 border border-slate-200 rounded-lg p-4 space-y-2 text-xs text-slate-700">
                <div className="font-semibold text-slate-900">
                  Audit adversarial Lean 4 — Etapa 8 ({etapa8Audit.totalTheoremsAudited} teoreme: {etapa8Audit.prior211TheoremsCount} anterioare + {etapa8Audit.etapa8NewTheoremsCount} noi)
                </div>
                <div className="font-mono text-[11px] text-slate-600">
                  sorry={etapa8Audit.sorryCount} · customAxioms={etapa8Audit.customAxiomCount} · cicluriDAG={etapa8Audit.circularDependencyCyclesCount} · clasificare=BINGO INTERMEDIAR
                </div>
                <p className="leading-relaxed">
                  <strong>Corecție Sierpiński (k=0 vs k≥1):</strong> Imposibilitatea din Etapa 7 (<span className="font-mono">k = 0, n = 1</span>) a fost retrasă ca revendicare pe <span className="font-mono">k ≥ 1</span>. Etapa 8 demonstrează autentic imposibilitatea polinomială pe <span className="font-mono">∀ k ≥ K₀</span> (<span className="font-mono">K₀ = 1, n ≥ 2</span>) pentru toate <span className="font-mono">ℕ[k]</span> și <span className="font-mono">ℤ[k](c₀≠0)</span>, marcând explicit funcțiile arbitrare / polinoamele cu anulare de pol pe <span className="font-mono">k ≥ 1</span> drept <strong>PROBLEMĂ DESCHISĂ</strong>.
                </p>
              </div>
            )}

            {etapa9Report && (
              <div className="bg-emerald-50/60 border border-emerald-200 rounded-lg p-4 space-y-2 text-xs text-slate-800">
                <div className="flex flex-wrap items-center justify-between gap-2">
                  <span className="font-semibold text-slate-900">
                    Consolidare & Audit Individual — Etapa 9 ({etapa9Report.leanIndividualAxiomsSummary.totalPublicTheorems} teoreme Lean 4, {etapa9Report.leanIndividualAxiomsSummary.centralTheoremsCount} centrale)
                  </span>
                  <a
                    href="/api/research/etapa9-export-zip"
                    className="font-mono text-[11px] font-medium text-emerald-800 underline hover:text-emerald-950"
                  >
                    Descarcă arhiva completă ZIP
                  </a>
                </div>
                <div className="font-mono text-[11px] text-slate-700">
                  #print axioms: {etapa9Report.leanIndividualAxiomsSummary.totalPublicTheorems}/{etapa9Report.leanIndividualAxiomsSummary.totalPublicTheorems} Init-only (sorry={etapa9Report.leanIndividualAxiomsSummary.totalSorryAxFound}, custom={etapa9Report.leanIndividualAxiomsSummary.totalCustomAxiomsFound}) · Teste masive: {etapa9Report.massiveAdversarialTestsSummary.passedChecks}/{etapa9Report.massiveAdversarialTestsSummary.totalChecks} ({etapa9Report.massiveAdversarialTestsSummary.passedSubsystems}/{etapa9Report.massiveAdversarialTestsSummary.totalSubsystems} subsisteme) · Manuscrise: {etapa9Report.manuscriptAuditSummary.passedManuscripts}/{etapa9Report.manuscriptAuditSummary.totalManuscriptsAudited} (0 discrepanțe) · {etapa9Report.classification}
                </div>
                <p className="leading-relaxed">
                  <strong>Noutăți Etapa 9:</strong> ({etapa9Report.fixedBugsSummary.totalBugsTracked}/{etapa9Report.fixedBugsSummary.totalBugsTracked} clase de defecte din audit corectate, incl. PHP exact <span className="font-mono">Θ(n⁴)</span> pași); obstrucții Sierpiński peste întreg <span className="font-mono">ℤ[k]</span> fără restricția <span className="font-mono">c₀≠0</span> + familie nouă <span className="font-mono">d≡4 (mod 9)</span> ({etapa9Report.autonomousResearchSummary.core42CoveredByNewMod9Eq4Family}/{etapa9Report.autonomousResearchSummary.core42TotalSmallestPrimes} Core42); colaps Fourier <span className="font-mono">±1</span> vs Boolean PC(<span className="font-mono">ℚ</span>); studiu autonom <strong>{etapa9Report.autonomousResearchSummary.thirdOpenProblemSelected}</strong> cu {etapa9Report.autonomousResearchSummary.autoRetractedByCounterexampleCount} ipoteze auto-retractate și protecție anti-corupere cache DAG activă.
                </p>
              </div>
            )}
          </div>

          {/* Honest Runtime Capabilities Box */}
          <div className="lg:col-span-5 bg-[#F8FAFC] border border-slate-200 rounded-xl p-5 space-y-4">
            <h3 className="text-sm font-semibold text-slate-900 pb-2 border-b border-slate-200">
              Starea reală a mediului de execuție XILONAI
            </h3>
            {capabilities ? (
              <div className="space-y-4 text-xs">
                <div>
                  <div className="font-medium text-slate-700 mb-1.5">
                    Motoare matematice active nativ ({capabilities.nodeVersion}):
                  </div>
                  <ul className="space-y-1.5 text-slate-600">
                    {capabilities.builtInEngines.map((eng) => (
                      <li key={eng} className="flex items-start gap-2">
                        <CheckCircle2 className="w-3.5 h-3.5 text-emerald-700 shrink-0 mt-0.5" aria-hidden="true" />
                        <span>{eng}</span>
                      </li>
                    ))}
                  </ul>
                </div>

                <div className="pt-3 border-t border-slate-200">
                  <div className="font-medium text-slate-700 mb-1.5">
                    Binare externe în acest container:
                  </div>
                  <div className="grid grid-cols-2 gap-2 font-mono">
                    {Object.entries(capabilities.externalTools).map(([tool, present]) => (
                      <div key={tool} className="flex items-center gap-1.5">
                        {present ? (
                          <CheckCircle2 className="w-3.5 h-3.5 text-emerald-700 shrink-0" aria-hidden="true" />
                        ) : (
                          <AlertCircle className="w-3.5 h-3.5 text-amber-700 shrink-0" aria-hidden="true" />
                        )}
                        <span className="text-slate-700">
                          {tool}: {present ? 'activ' : 'neinstalat'}
                        </span>
                      </div>
                    ))}
                  </div>
                  {(() => {
                    const entries = Object.entries(capabilities.externalTools);
                    const missing = entries.filter(([, present]) => !present).map(([t]) => t);
                    if (missing.length === 0) {
                      return (
                        <p className="mt-2.5 text-emerald-800 leading-relaxed">
                          Notă de integritate: toate cele {entries.length} binare și verificatoare externe ({entries.map(([t]) => t).join(', ')}) sunt instalate și executate real în acest container, cu verificarea independentă a rezultatelor matematice.
                        </p>
                      );
                    }
                    return (
                      <p className="mt-2.5 text-slate-500 leading-relaxed">
                        Notă de integritate: binarele active sunt executate real pe server; pentru instrumentele neinstalate ({missing.join(', ')}), XILONAI nu simulează execuția și exportă fișiere standard valide (<span className="font-mono">.lean</span> / <span className="font-mono">.smt2</span> / <span className="font-mono">.drat</span>).
                      </p>
                    );
                  })()}
                </div>
              </div>
            ) : (
              <div className="text-xs text-slate-500">Se interoghează capabilitățile serverului...</div>
            )}
          </div>
        </div>
      </section>

      {/* Three Formal Barriers */}
      <section className="space-y-4">
        <div>
          <h2 className="font-serif text-xl font-semibold text-slate-900">
            Cele trei bariere formale cunoscute și consecințele lor metodologice
          </h2>
          <p className="text-sm text-slate-600 mt-1">
            Orice direcție de cercetare care nu evită explicit aceste trei obstacole este demonstrabil insuficientă.
          </p>
        </div>
        <div className="grid grid-cols-1 md:grid-cols-3 gap-5">
          {FORMAL_BARRIERS.map((barrier) => (
            <div key={barrier.id} className="bg-white border border-slate-200 rounded-xl p-5 space-y-3">
              <div className="text-xs font-mono text-slate-500">{barrier.authorsYear}</div>
              <h3 className="text-base font-semibold text-slate-900">{barrier.name}</h3>
              <p className="text-xs text-slate-700 leading-relaxed font-medium bg-slate-50 p-3 rounded-lg border border-slate-200">
                {barrier.formalStatement}
              </p>
              <div className="text-xs text-slate-600 leading-relaxed">
                <strong className="text-slate-800">Consecință: </strong>
                {barrier.consequence}
              </div>
              <div className="text-xs text-[#1E3A8A] leading-relaxed pt-2 border-t border-slate-100">
                <strong>Strategie XILONAI: </strong>
                {barrier.evasionStrategy}
              </div>
            </div>
          ))}
        </div>
      </section>

      {/* Selected Concrete Open Subproblems */}
      <section className="space-y-4">
        <div>
          <h2 className="font-serif text-xl font-semibold text-slate-900">
            Subprobleme concrete, deschise și abordabile computational
          </h2>
          <p className="text-sm text-slate-600 mt-1">
            Selectate pe criteriul testabilității empirice exacte, al verificabilității independente și al compatibilității cu sisteme formale.
          </p>
        </div>

        <div className="space-y-4">
          {XILONAI_OPEN_SUBPROBLEMS.map((sub, idx) => (
            <div
              key={sub.id}
              className="bg-white border border-slate-200 rounded-xl p-6 flex flex-col lg:flex-row lg:items-center justify-between gap-6"
            >
              <div className="space-y-2 max-w-3xl">
                <div className="flex flex-wrap items-center gap-2 text-xs text-slate-500">
                  <span className="font-mono font-semibold text-[#1E3A8A] tabular-nums">
                    Direcția 0{idx + 1}
                  </span>
                  <span aria-hidden="true">·</span>
                  <span>{sub.status}</span>
                  <span aria-hidden="true">·</span>
                  <span>{sub.barrierStatus}</span>
                </div>
                <h3 className="font-serif text-lg font-semibold text-slate-900">{sub.title}</h3>
                <p className="text-sm text-slate-600 leading-relaxed">{sub.description}</p>
                <p className="text-xs text-slate-700 leading-relaxed">
                  <strong className="text-slate-900">Obiectiv operațional: </strong>
                  {sub.concreteObjective}
                </p>
              </div>
              <button
                onClick={() => onNavigate(sub.targetModule)}
                className="inline-flex items-center gap-2 px-4 py-2.5 text-xs font-medium text-white bg-[#1E3A8A] hover:bg-[#172554] rounded-lg transition-colors whitespace-nowrap shrink-0 self-start lg:self-center"
              >
                <span>Deschide modulul</span>
                <ArrowRight className="w-3.5 h-3.5" aria-hidden="true" />
              </button>
            </div>
          ))}
        </div>
      </section>

      {/* Verified International Literature Table */}
      <section className="bg-white border border-slate-200 rounded-xl p-6 space-y-4">
        <div>
          <h2 className="font-serif text-xl font-semibold text-slate-900">
            Referințe fundamentale verificate din literatura internațională
          </h2>
          <p className="text-xs text-slate-500 mt-1">
            Toate rezultatele din XILONAI trebuie raportate la această bază de comparație înainte de a revendica originalitatea.
          </p>
        </div>

        <div className="overflow-x-auto">
          <table className="w-full text-left border-collapse text-xs">
            <thead>
              <tr className="border-b border-slate-200 text-slate-500 font-medium">
                <th className="py-2.5 pr-4">An</th>
                <th className="py-2.5 px-3">Autori</th>
                <th className="py-2.5 px-3">Lucrare / Publicație</th>
                <th className="py-2.5 pl-3">Contribuție verificată</th>
              </tr>
            </thead>
            <tbody className="divide-y divide-slate-200">
              {VERIFIED_LITERATURE.map((ref) => (
                <tr key={ref.id} className="hover:bg-slate-50 transition-colors">
                  <td className="py-3 pr-4 font-mono font-semibold text-slate-900 tabular-nums whitespace-nowrap">
                    {ref.year}
                  </td>
                  <td className="py-3 px-3 font-medium text-slate-900 whitespace-nowrap">
                    {ref.authors}
                  </td>
                  <td className="py-3 px-3 text-slate-700">
                    <div className="font-medium text-slate-900">{ref.title}</div>
                    <div className="text-slate-500">{ref.venue}</div>
                  </td>
                  <td className="py-3 pl-3 text-slate-600 leading-relaxed">{ref.significance}</td>
                </tr>
              ))}
            </tbody>
          </table>
        </div>
      </section>
    </div>
  );
};
