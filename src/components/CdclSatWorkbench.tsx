import React, { useState } from 'react';
import {
  Play,
  ShieldCheck,
  CheckCircle2,
  XCircle,
  Download,
  Bookmark,
} from 'lucide-react';

interface SolveResponse {
  inputHash: string;
  numVars: number;
  numClauses: number;
  parseWarnings: string[];
  result: {
    status: 'SAT' | 'UNSAT' | 'BUDGET_EXCEEDED';
    model: number[] | null;
    rupProof: Array<{ type: 'add' | 'empty'; clause: number[]; reason: string }>;
    rupText: string;
    stats: {
      decisions: number;
      propagations: number;
      conflicts: number;
      learnedClauses: number;
      maxDecisionLevel: number;
      elapsedMs: number;
    };
  };
  modelVerification: { valid: boolean; failingClause: number | null; checkedClauses: number; reason: string } | null;
  rupVerification: {
    verified: boolean;
    checkedSteps: number;
    derivedEmptyClause: boolean;
    failureStep: number | null;
    reason: string;
    elapsedMs: number;
  } | null;
  pythonCrossCheck: {
    executed: boolean;
    valid?: boolean;
    verified?: boolean;
    reason?: string;
  } | null;
  artifacts: {
    dimacs: string;
    rup: string;
    smt2: string;
    lean4: string;
    lean4ProofComplete: boolean;
    lean4Classification: 'COMPLETE_DECIDE_PROOF' | 'SPECIFICATION_ONLY_NO_PROOF';
  };
}

const DEFAULT_DIMACS = `c XILONAI Instanță inițială: Principiul Cutiei PHP_3^4 (4 porumbei în 3 cuiburi)
p cnf 12 22
1 2 3 0
4 5 6 0
7 8 9 0
10 11 12 0
-1 -4 0
-1 -7 0
-1 -10 0
-4 -7 0
-4 -10 0
-7 -10 0
-2 -5 0
-2 -8 0
-2 -11 0
-5 -8 0
-5 -11 0
-8 -11 0
-3 -6 0
-3 -9 0
-3 -12 0
-6 -9 0
-6 -12 0
-9 -12 0`;

function downloadText(filename: string, content: string) {
  const blob = new Blob([content], { type: 'text/plain;charset=utf-8' });
  const url = URL.createObjectURL(blob);
  const a = document.createElement('a');
  a.href = url;
  a.download = filename;
  a.click();
  URL.revokeObjectURL(url);
}

export const CdclSatWorkbench: React.FC = () => {
  const [dimacsText, setDimacsText] = useState<string>(DEFAULT_DIMACS);
  const [paramN, setParamN] = useState<number>(3);
  const [selectedFamily, setSelectedFamily] = useState<
    'php' | 'tseitin-unsat' | 'tseitin-sat' | 'k4-3color' | 'petersen-3color'
  >('php');
  const [saveToArchive, setSaveToArchive] = useState<boolean>(true);
  const [loading, setLoading] = useState<boolean>(false);
  const [error, setError] = useState<string | null>(null);
  const [response, setResponse] = useState<SolveResponse | null>(null);
  const [artifactTab, setArtifactTab] = useState<'rup' | 'smt2' | 'lean4'>('rup');
  const [editableRup, setEditableRup] = useState<string>('');
  const [standaloneVerify, setStandaloneVerify] = useState<{
    verified: boolean;
    reason: string;
    checkedSteps: number;
    pythonCrossCheck?: { executed: boolean; verified?: boolean; reason?: string };
  } | null>(null);

  const handleGenerate = async () => {
    setError(null);
    try {
      const res = await fetch('/api/research/generate-cnf', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ family: selectedFamily, param: paramN }),
      });
      const data = await res.json();
      if (!res.ok) throw new Error(data.error || 'Eroare la generare');
      setDimacsText(data.dimacs);
      setResponse(null);
      setStandaloneVerify(null);
    } catch (e) {
      setError((e as Error).message);
    }
  };

  const handleSolve = async () => {
    setLoading(true);
    setError(null);
    setStandaloneVerify(null);
    try {
      const res = await fetch('/api/research/solve-sat', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          dimacsText,
          maxConflicts: 30000,
          saveToArchive,
          title: `CDCL ${selectedFamily} (n=${paramN})`,
        }),
      });
      const data = await res.json();
      if (!res.ok) throw new Error(data.error || 'Eroare la rulare CDCL');
      setResponse(data);
      setEditableRup(data.artifacts.rup || '');
    } catch (e) {
      setError((e as Error).message);
    } finally {
      setLoading(false);
    }
  };

  const handleStandaloneVerify = async () => {
    setError(null);
    try {
      const res = await fetch('/api/research/verify-rup', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          dimacsText,
          rupText: editableRup,
        }),
      });
      const data = await res.json();
      if (!res.ok) throw new Error(data.error || 'Eroare la verificare RUP');
      setStandaloneVerify(data);
    } catch (e) {
      setError((e as Error).message);
    }
  };

  return (
    <div className="space-y-6">
      <div className="bg-white border border-slate-200 rounded-xl p-6 space-y-5">
        <div className="flex flex-wrap items-center justify-between gap-4 pb-4 border-b border-slate-200">
          <div>
            <h1 className="font-serif text-2xl font-semibold text-slate-900">
              Motor SAT CDCL (1-UIP) și Verificator Independent RUP
            </h1>
            <p className="text-xs text-slate-600 mt-1">
              Rezolvă formule în format DIMACS CNF, emite certificate RUP (subset RUP al DRAT, fără inferențe RAT) și le verifică independent în TypeScript și Python 3.11.
            </p>
          </div>
          <label className="inline-flex items-center gap-2 text-xs text-slate-700 cursor-pointer">
            <input
              type="checkbox"
              checked={saveToArchive}
              onChange={(e) => setSaveToArchive(e.target.checked)}
              className="accent-[#1E3A8A]"
            />
            <Bookmark className="w-3.5 h-3.5 text-slate-500" aria-hidden="true" />
            <span>Arhivează automat rularea în experiments.jsonl</span>
          </label>
        </div>

        <div className="flex flex-wrap items-end gap-3 bg-[#F8FAFC] p-4 rounded-lg border border-slate-200">
          <div className="space-y-1">
            <label htmlFor="cnf-family" className="block text-xs font-medium text-slate-700">
              Familie combinatorică
            </label>
            <select
              id="cnf-family"
              value={selectedFamily}
              onChange={(e) => setSelectedFamily(e.target.value as typeof selectedFamily)}
              className="text-xs font-medium text-slate-900 bg-white border border-slate-300 rounded-lg px-3 py-2"
            >
              <option value="php">Principiul Cutiei PHP_n^(n+1) (UNSAT)</option>
              <option value="tseitin-unsat">Tseitin pe graf 3-regulat (paritate impară · UNSAT)</option>
              <option value="tseitin-sat">Tseitin pe graf 3-regulat (paritate pară · SAT)</option>
              <option value="k4-3color">3-Colorare K₄ (UNSAT)</option>
              <option value="petersen-3color">3-Colorare Graf Petersen (SAT)</option>
            </select>
          </div>

          <div className="space-y-1">
            <label htmlFor="cnf-param" className="block text-xs font-medium text-slate-700">
              Parametru n
            </label>
            <input
              id="cnf-param"
              type="number"
              min={2}
              max={8}
              value={paramN}
              onChange={(e) => setParamN(Math.max(2, Math.min(8, Number(e.target.value) || 2)))}
              className="w-20 font-mono text-xs text-slate-900 bg-white border border-slate-300 rounded-lg px-3 py-2 tabular-nums"
            />
          </div>

          <button
            onClick={handleGenerate}
            className="px-4 py-2 text-xs font-medium text-slate-800 bg-white border border-slate-300 hover:bg-slate-50 rounded-lg transition-colors whitespace-nowrap"
          >
            Generează DIMACS CNF
          </button>

          <button
            onClick={handleSolve}
            disabled={loading}
            className="inline-flex items-center gap-2 px-4 py-2 text-xs font-medium text-white bg-[#1E3A8A] hover:bg-[#172554] disabled:opacity-50 rounded-lg transition-colors whitespace-nowrap ml-auto"
          >
            <Play className="w-3.5 h-3.5" aria-hidden="true" />
            <span>{loading ? 'Se execută CDCL...' : 'Execută CDCL + Verificator'}</span>
          </button>
        </div>

        {error && (
          <div className="p-3 bg-red-50 border border-red-200 rounded-lg text-xs text-red-800">
            {error}
          </div>
        )}

        <div className="grid grid-cols-1 lg:grid-cols-12 gap-6 items-start">
          <div className="lg:col-span-5 space-y-2">
            <div className="flex items-center justify-between text-xs">
              <label htmlFor="dimacs-editor" className="font-semibold text-slate-900">
                Intrare formală DIMACS CNF
              </label>
              <button
                onClick={() => downloadText('xilonai_instance.cnf', dimacsText)}
                className="inline-flex items-center gap-1 text-slate-600 hover:text-slate-900"
              >
                <Download className="w-3.5 h-3.5" aria-hidden="true" />
                <span>.cnf</span>
              </button>
            </div>
            <textarea
              id="dimacs-editor"
              value={dimacsText}
              onChange={(e) => setDimacsText(e.target.value)}
              rows={16}
              spellCheck={false}
              className="w-full font-mono text-xs bg-[#F8FAFC] border border-slate-300 rounded-lg p-3.5 text-slate-900 focus:outline-none focus:border-[#1E3A8A]"
            />
          </div>

          <div className="lg:col-span-7 space-y-5">
            {!response ? (
              <div className="bg-[#F8FAFC] border border-slate-200 rounded-lg p-8 text-center space-y-2">
                <div className="text-sm font-medium text-slate-900">
                  Nicio rulare executată pe formula curentă
                </div>
                <p className="text-xs text-slate-500 max-w-md mx-auto">
                  Apăsați „Execută CDCL + Verificator” pentru a rula solverul cu învățare 1-UIP, a verifica independent în TypeScript + Python 3.11 și a genera exporturile RUP / SMT2 / Lean 4.
                </p>
              </div>
            ) : (
              <>
                <div className="bg-[#F8FAFC] border border-slate-200 rounded-lg p-5 space-y-4">
                  <div className="flex flex-wrap items-center justify-between gap-3 pb-3 border-b border-slate-200">
                    <div className="flex items-center gap-2.5">
                      {response.result.status === 'SAT' ? (
                        <CheckCircle2 className="w-5 h-5 text-emerald-700 shrink-0" aria-hidden="true" />
                      ) : (
                        <ShieldCheck className="w-5 h-5 text-[#1E3A8A] shrink-0" aria-hidden="true" />
                      )}
                      <span className="font-mono text-sm font-semibold text-slate-900">
                        Verdict CDCL: {response.result.status}
                      </span>
                    </div>
                    <span className="font-mono text-[11px] text-slate-500">
                      SHA-256: {response.inputHash.slice(0, 16)}…
                    </span>
                  </div>

                  <dl className="grid grid-cols-2 sm:grid-cols-4 gap-3 text-xs">
                    <div>
                      <dt className="text-slate-500">Conflicte</dt>
                      <dd className="font-mono font-semibold text-slate-900 tabular-nums mt-0.5">
                        {response.result.stats.conflicts}
                      </dd>
                    </div>
                    <div>
                      <dt className="text-slate-500">Clauze învățate</dt>
                      <dd className="font-mono font-semibold text-slate-900 tabular-nums mt-0.5">
                        {response.result.stats.learnedClauses}
                      </dd>
                    </div>
                    <div>
                      <dt className="text-slate-500">Propagări</dt>
                      <dd className="font-mono font-semibold text-slate-900 tabular-nums mt-0.5">
                        {response.result.stats.propagations}
                      </dd>
                    </div>
                    <div>
                      <dt className="text-slate-500">Timp execuție</dt>
                      <dd className="font-mono font-semibold text-slate-900 tabular-nums mt-0.5">
                        {response.result.stats.elapsedMs.toFixed(2)} ms
                      </dd>
                    </div>
                  </dl>

                  {response.rupVerification && (
                    <div
                      className={`p-3 rounded-lg border text-xs space-y-1 ${
                        response.rupVerification.verified
                          ? 'bg-emerald-50/70 border-emerald-200 text-emerald-900'
                          : 'bg-red-50/70 border-red-200 text-red-900'
                      }`}
                    >
                      <div className="font-semibold flex items-center gap-1.5">
                        {response.rupVerification.verified ? (
                          <CheckCircle2 className="w-4 h-4 shrink-0" aria-hidden="true" />
                        ) : (
                          <XCircle className="w-4 h-4 shrink-0" aria-hidden="true" />
                        )}
                        <span>
                          Verificator Independent RUP:{' '}
                          {response.rupVerification.verified ? 'CERTIFICAT VALID' : 'RESPINS'}
                        </span>
                      </div>
                      <div>{response.rupVerification.reason}</div>
                      {response.pythonCrossCheck?.executed && (
                        <div className="font-mono text-[11px] pt-1">
                          Cross-check Python 3.11: {response.pythonCrossCheck.reason}
                        </div>
                      )}
                    </div>
                  )}

                  {response.modelVerification && response.result.model && (
                    <div className="p-3 rounded-lg border bg-emerald-50/70 border-emerald-200 text-xs text-emerald-900 space-y-1">
                      <div className="font-semibold">{response.modelVerification.reason}</div>
                      <div className="font-mono break-all">{response.result.model.join(' ')}</div>
                      {response.pythonCrossCheck?.executed && (
                        <div className="font-mono text-[11px] pt-1">
                          Cross-check Python 3.11: {response.pythonCrossCheck.reason}
                        </div>
                      )}
                    </div>
                  )}
                </div>

                <div className="border border-slate-200 rounded-lg overflow-hidden">
                  <div className="flex flex-wrap items-center justify-between gap-2 px-4 py-2.5 bg-slate-50 border-b border-slate-200">
                    <div className="flex items-center gap-1">
                      <button
                        onClick={() => setArtifactTab('rup')}
                        className={`px-3 py-1 text-xs font-medium rounded-md ${
                          artifactTab === 'rup'
                            ? 'bg-white text-slate-900 shadow-sm'
                            : 'text-slate-600 hover:text-slate-900'
                        }`}
                      >
                        Certificat RUP
                      </button>
                      <button
                        onClick={() => setArtifactTab('smt2')}
                        className={`px-3 py-1 text-xs font-medium rounded-md ${
                          artifactTab === 'smt2'
                            ? 'bg-white text-slate-900 shadow-sm'
                            : 'text-slate-600 hover:text-slate-900'
                        }`}
                      >
                        SMT-LIB v2
                      </button>
                      <button
                        onClick={() => setArtifactTab('lean4')}
                        className={`px-3 py-1 text-xs font-medium rounded-md ${
                          artifactTab === 'lean4'
                            ? 'bg-white text-slate-900 shadow-sm'
                            : 'text-slate-600 hover:text-slate-900'
                        }`}
                      >
                        Lean 4 ({response.artifacts.lean4ProofComplete ? 'decide' : 'doar specificație'})
                      </button>
                    </div>
                    <button
                      onClick={() => {
                        const map = {
                          rup: ['proof.rup', editableRup],
                          smt2: ['formula.smt2', response.artifacts.smt2],
                          lean4: ['xilonai_lemma.lean', response.artifacts.lean4],
                        } as const;
                        downloadText(map[artifactTab][0], map[artifactTab][1]);
                      }}
                      className="inline-flex items-center gap-1 text-xs font-medium text-[#1E3A8A] hover:underline"
                    >
                      <Download className="w-3.5 h-3.5" aria-hidden="true" />
                      <span>Descarcă .{artifactTab === 'smt2' ? 'smt2' : artifactTab === 'lean4' ? 'lean' : 'rup'}</span>
                    </button>
                  </div>

                  {artifactTab === 'rup' ? (
                    <div className="p-4 space-y-3 bg-white">
                      <div className="flex items-center justify-between gap-2 text-xs text-slate-600">
                        <span>
                          Puteți modifica certificatul RUP de mai jos și rula verificatorul independent (TypeScript + Python):
                        </span>
                        <button
                          onClick={handleStandaloneVerify}
                          className="px-3 py-1.5 text-xs font-medium text-white bg-[#1E3A8A] hover:bg-[#172554] rounded-md whitespace-nowrap shrink-0"
                        >
                          Re-verifică RUP manual
                        </button>
                      </div>
                      <textarea
                        value={editableRup}
                        onChange={(e) => setEditableRup(e.target.value)}
                        rows={8}
                        spellCheck={false}
                        placeholder="Pentru instanțe SAT nu există certificat UNSAT RUP."
                        className="w-full font-mono text-xs bg-[#F8FAFC] border border-slate-200 rounded-lg p-3 text-slate-800"
                      />
                      {standaloneVerify && (
                        <div
                          className={`p-2.5 rounded-lg border text-xs ${
                            standaloneVerify.verified
                              ? 'bg-emerald-50 border-emerald-200 text-emerald-900'
                              : 'bg-red-50 border-red-200 text-red-900'
                          }`}
                        >
                          <div>{standaloneVerify.reason}</div>
                          {standaloneVerify.pythonCrossCheck?.executed && (
                            <div className="font-mono text-[11px] mt-1">
                              {standaloneVerify.pythonCrossCheck.reason}
                            </div>
                          )}
                        </div>
                      )}
                    </div>
                  ) : (
                    <pre className="p-4 bg-white font-mono text-xs text-slate-800 overflow-x-auto max-h-72">
                      {artifactTab === 'smt2' ? response.artifacts.smt2 : response.artifacts.lean4}
                    </pre>
                  )}
                </div>
              </>
            )}
          </div>
        </div>
      </div>
    </div>
  );
};
