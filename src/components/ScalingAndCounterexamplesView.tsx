import React, { useState } from 'react';
import { Play, Search, CheckCircle2, AlertTriangle } from 'lucide-react';

interface ScalingRow {
  n: number;
  numVars: number;
  numClauses: number;
  cdclStatus: string;
  cdclConflicts: number;
  cdclLearned: number;
  cdclMs: number;
  rupVerified: boolean;
  f2Ops: number | null;
  f2Consistent: boolean | null;
}

interface GraphSearchResult {
  nVertices: number;
  graphsInspected: number;
  triangleFreeCount: number;
  non3ColorableTriangleFreeCount: number;
  smallestWitnessEdges: Array<[number, number]> | null;
  conclusion: string;
  elapsedMs: number;
}

export const ScalingAndCounterexamplesView: React.FC = () => {
  const [family, setFamily] = useState<'php' | 'tseitin'>('tseitin');
  const [maxN, setMaxN] = useState<number>(6);
  const [scalingRows, setScalingRows] = useState<ScalingRow[]>([]);
  const [loadingScale, setLoadingScale] = useState<boolean>(false);

  const [graphN, setGraphN] = useState<number>(6);
  const [graphResult, setGraphResult] = useState<GraphSearchResult | null>(null);
  const [loadingGraph, setLoadingGraph] = useState<boolean>(false);

  const runScaling = async () => {
    setLoadingScale(true);
    try {
      const res = await fetch('/api/research/benchmark-scaling', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          family,
          minN: 2,
          maxN,
          saveToArchive: true,
        }),
      });
      const data = await res.json();
      if (res.ok) setScalingRows(data.rows || []);
    } finally {
      setLoadingScale(false);
    }
  };

  const runGraphSearch = async () => {
    setLoadingGraph(true);
    try {
      const res = await fetch('/api/research/graph-search', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          nVertices: graphN,
          saveToArchive: true,
        }),
      });
      const data = await res.json();
      if (res.ok) setGraphResult(data);
    } finally {
      setLoadingGraph(false);
    }
  };

  return (
    <div className="space-y-8">
      {/* Experiment 1: Empirical Proof Complexity Scaling */}
      <section className="bg-white border border-slate-200 rounded-xl p-6 space-y-5">
        <div className="flex flex-wrap items-center justify-between gap-4 pb-4 border-b border-slate-200">
          <div>
            <h1 className="font-serif text-2xl font-semibold text-slate-900">
              Experimente Asimptotice: Rezoluție (CDCL) vs. Algebră 𝔽₂
            </h1>
            <p className="text-xs text-slate-600 mt-1">
              Măsoară creșterea reală a conflictelor și a dimensiunii dovezii RUP odată cu parametrul n, comparativ cu eliminarea Gaussiană în 𝔽₂.
            </p>
          </div>
        </div>

        <div className="flex flex-wrap items-end gap-4 bg-[#F8FAFC] p-4 rounded-lg border border-slate-200">
          <div className="space-y-1">
            <label htmlFor="scale-family" className="block text-xs font-medium text-slate-700">
              Familie parametrică
            </label>
            <select
              id="scale-family"
              value={family}
              onChange={(e) => {
                const f = e.target.value as 'php' | 'tseitin';
                setFamily(f);
                setMaxN(f === 'php' ? 5 : 6);
              }}
              className="text-xs font-medium text-slate-900 bg-white border border-slate-300 rounded-lg px-3 py-2"
            >
              <option value="tseitin">Formule Tseitin pe grafuri 3-regulate (CDCL vs 𝔽₂)</option>
              <option value="php">Principiul Cutiei PHP_n^(n+1) (CDCL Rezoluție)</option>
            </select>
          </div>

          <div className="space-y-1">
            <label htmlFor="scale-max-n" className="block text-xs font-medium text-slate-700">
              Limită superioară parametru
            </label>
            <select
              id="scale-max-n"
              value={maxN}
              onChange={(e) => setMaxN(Number(e.target.value))}
              className="text-xs font-mono text-slate-900 bg-white border border-slate-300 rounded-lg px-3 py-2"
            >
              {family === 'php' ? (
                <>
                  <option value={4}>n = 2..4</option>
                  <option value={5}>n = 2..5</option>
                  <option value={6}>n = 2..6</option>
                </>
              ) : (
                <>
                  <option value={5}>v = 4..10</option>
                  <option value={6}>v = 4..12</option>
                  <option value={7}>v = 4..14</option>
                </>
              )}
            </select>
          </div>

          <button
            onClick={runScaling}
            disabled={loadingScale}
            className="inline-flex items-center gap-2 px-4 py-2 text-xs font-medium text-white bg-[#1E3A8A] hover:bg-[#172554] disabled:opacity-50 rounded-lg transition-colors whitespace-nowrap ml-auto"
          >
            <Play className="w-3.5 h-3.5" aria-hidden="true" />
            <span>{loadingScale ? 'Se măsoară...' : 'Rulează experiment de scalare'}</span>
          </button>
        </div>

        {scalingRows.length > 0 ? (
          <div className="overflow-x-auto">
            <table className="w-full text-left border-collapse text-xs">
              <thead>
                <tr className="border-b border-slate-200 text-slate-500 font-medium">
                  <th className="py-2.5 pr-3">Parametru</th>
                  <th className="py-2.5 px-3 text-right">Var / Clauze</th>
                  <th className="py-2.5 px-3">Verdict CDCL</th>
                  <th className="py-2.5 px-3 text-right">Conflicte CDCL</th>
                  <th className="py-2.5 px-3 text-right">Clauze RUP</th>
                  <th className="py-2.5 px-3 text-right">Timp (ms)</th>
                  <th className="py-2.5 px-3 text-center">Audit RUP</th>
                  {family === 'tseitin' && (
                    <th className="py-2.5 pl-3 text-right">Operații Gauss 𝔽₂</th>
                  )}
                </tr>
              </thead>
              <tbody className="divide-y divide-slate-200">
                {scalingRows.map((row) => (
                  <tr key={row.n} className="hover:bg-slate-50">
                    <td className="py-2.5 pr-3 font-mono font-semibold text-slate-900 tabular-nums">
                      {family === 'php' ? `PHP_${row.n}^{${row.n + 1}}` : `G_${row.n}`}
                    </td>
                    <td className="py-2.5 px-3 text-right font-mono text-slate-600 tabular-nums">
                      {row.numVars} / {row.numClauses}
                    </td>
                    <td className="py-2.5 px-3 font-mono text-slate-800">{row.cdclStatus}</td>
                    <td className="py-2.5 px-3 text-right font-mono font-semibold text-slate-900 tabular-nums">
                      {row.cdclConflicts.toLocaleString('ro-RO')}
                    </td>
                    <td className="py-2.5 px-3 text-right font-mono text-slate-700 tabular-nums">
                      {row.cdclLearned.toLocaleString('ro-RO')}
                    </td>
                    <td className="py-2.5 px-3 text-right font-mono text-slate-700 tabular-nums">
                      {row.cdclMs.toFixed(2)}
                    </td>
                    <td className="py-2.5 px-3 text-center font-mono">
                      {row.rupVerified ? (
                        <span className="inline-flex items-center gap-1 text-emerald-700">
                          <CheckCircle2 className="w-3.5 h-3.5" aria-hidden="true" />
                          <span>VALID</span>
                        </span>
                      ) : (
                        <span className="inline-flex items-center gap-1 text-amber-700">
                          <AlertTriangle className="w-3.5 h-3.5" aria-hidden="true" />
                          <span>LIMITĂ</span>
                        </span>
                      )}
                    </td>
                    {family === 'tseitin' && (
                      <td className="py-2.5 pl-3 text-right font-mono font-semibold text-[#1E3A8A] tabular-nums">
                        {row.f2Ops !== null ? `${row.f2Ops} op (UNSAT)` : '—'}
                      </td>
                    )}
                  </tr>
                ))}
              </tbody>
            </table>
          </div>
        ) : (
          <div className="p-6 bg-[#F8FAFC] border border-slate-200 rounded-lg text-xs text-slate-600 text-center">
            Rulați experimentul pentru a colecta date empirice reale (salvate automat în arhivă).
          </div>
        )}
      </section>

      {/* Experiment 2: Exact Combinatorial Counterexample Search */}
      <section className="bg-white border border-slate-200 rounded-xl p-6 space-y-5">
        <div className="pb-4 border-b border-slate-200">
          <h2 className="font-serif text-xl font-semibold text-slate-900">
            Căutător Exact de Contraexemple Combinatorice (Grafuri fără K₃ vs. 3-Colorare)
          </h2>
          <p className="text-xs text-slate-600 mt-1">
            Testează ipoteza: „Există un graf neorientat fără triunghiuri (K₃-free) cu n vârfuri care nu este 3-colorabil?” prin enumerare exactă cu tăiere combinatorică.
          </p>
        </div>

        <div className="flex flex-wrap items-end gap-4 bg-[#F8FAFC] p-4 rounded-lg border border-slate-200">
          <div className="space-y-1">
            <label htmlFor="graph-search-n" className="block text-xs font-medium text-slate-700">
              Număr de vârfuri n (4 ≤ n ≤ 7)
            </label>
            <select
              id="graph-search-n"
              value={graphN}
              onChange={(e) => setGraphN(Number(e.target.value))}
              className="text-xs font-mono text-slate-900 bg-white border border-slate-300 rounded-lg px-3 py-2"
            >
              <option value={4}>n = 4 vârfuri</option>
              <option value={5}>n = 5 vârfuri</option>
              <option value={6}>n = 6 vârfuri</option>
              <option value={7}>n = 7 vârfuri</option>
            </select>
          </div>

          <button
            onClick={runGraphSearch}
            disabled={loadingGraph}
            className="inline-flex items-center gap-2 px-4 py-2 text-xs font-medium text-white bg-[#1E3A8A] hover:bg-[#172554] disabled:opacity-50 rounded-lg transition-colors whitespace-nowrap ml-auto"
          >
            <Search className="w-3.5 h-3.5" aria-hidden="true" />
            <span>{loadingGraph ? 'Se caută...' : 'Execută căutare exactă'}</span>
          </button>
        </div>

        {graphResult && (
          <div className="bg-[#F8FAFC] border border-slate-200 rounded-lg p-5 space-y-4">
            <dl className="grid grid-cols-2 sm:grid-cols-4 gap-4 text-xs">
              <div>
                <dt className="text-slate-500">Grafuri fără K₃ inspectate</dt>
                <dd className="font-mono font-semibold text-slate-900 tabular-nums mt-0.5">
                  {graphResult.triangleFreeCount.toLocaleString('ro-RO')}
                </dd>
              </div>
              <div>
                <dt className="text-slate-500">Ne-3-colorabile găsite</dt>
                <dd className="font-mono font-semibold text-slate-900 tabular-nums mt-0.5">
                  {graphResult.non3ColorableTriangleFreeCount}
                </dd>
              </div>
              <div>
                <dt className="text-slate-500">Statut rezultat</dt>
                <dd className="font-mono font-semibold text-[#1E3A8A] mt-0.5">
                  {graphResult.smallestWitnessEdges ? 'CONTRAEXEMPLU' : 'REZULTAT NEGATIV'}
                </dd>
              </div>
              <div>
                <dt className="text-slate-500">Timp execuție</dt>
                <dd className="font-mono font-semibold text-slate-900 tabular-nums mt-0.5">
                  {graphResult.elapsedMs.toFixed(2)} ms
                </dd>
              </div>
            </dl>
            <p className="text-xs text-slate-700 leading-relaxed pt-2 border-t border-slate-200">
              {graphResult.conclusion}
            </p>
          </div>
        )}
      </section>
    </div>
  );
};
