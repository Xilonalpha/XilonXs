import React, { useEffect, useState } from 'react';
import { Download, RefreshCw, Trash2, CheckCircle2, AlertTriangle } from 'lucide-react';
import type { ArchivedExperiment } from '../../server';

export const ResearchArchiveView: React.FC = () => {
  const [experiments, setExperiments] = useState<ArchivedExperiment[]>([]);
  const [loading, setLoading] = useState<boolean>(true);
  const [filter, setFilter] = useState<'ALL' | 'NEGATIVE'>('ALL');

  const loadArchive = async () => {
    setLoading(true);
    try {
      const res = await fetch('/api/research/archive');
      const data = await res.json();
      setExperiments(data.experiments || []);
    } finally {
      setLoading(false);
    }
  };

  useEffect(() => {
    loadArchive();
  }, []);

  const handleClear = async () => {
    await fetch('/api/research/archive', { method: 'DELETE' });
    setExperiments([]);
  };

  const filtered =
    filter === 'NEGATIVE'
      ? experiments.filter((e) => e.isNegativeResult)
      : experiments;

  return (
    <div className="bg-white border border-slate-200 rounded-xl p-6 space-y-5">
      <div className="flex flex-wrap items-center justify-between gap-4 pb-4 border-b border-slate-200">
        <div>
          <h1 className="font-serif text-2xl font-semibold text-slate-900">
            Arhivă Reproductibilă (experiments.jsonl)
          </h1>
          <p className="text-xs text-slate-600 mt-1">
            Toate rulările, certificatele RUP/DRAT, hash-urile SHA-256 și rezultatele negative salvate pe disc pentru reproducere independentă.
          </p>
        </div>

        <div className="flex flex-wrap items-center gap-2">
          <div className="flex items-center gap-1 p-1 bg-slate-100 rounded-lg">
            <button
              onClick={() => setFilter('ALL')}
              className={`px-3 py-1 text-xs font-medium rounded-md ${
                filter === 'ALL' ? 'bg-white text-slate-900 shadow-sm' : 'text-slate-600'
              }`}
            >
              Toate ({experiments.length})
            </button>
            <button
              onClick={() => setFilter('NEGATIVE')}
              className={`px-3 py-1 text-xs font-medium rounded-md ${
                filter === 'NEGATIVE' ? 'bg-white text-slate-900 shadow-sm' : 'text-slate-600'
              }`}
            >
              Rezultate negative ({experiments.filter((e) => e.isNegativeResult).length})
            </button>
          </div>

          <button
            onClick={loadArchive}
            className="inline-flex items-center gap-1.5 px-3 py-1.5 text-xs font-medium text-slate-700 border border-slate-200 hover:bg-slate-50 rounded-lg"
          >
            <RefreshCw className="w-3.5 h-3.5" aria-hidden="true" />
            <span>Reîmprospătează</span>
          </button>

          <a
            href="/api/research/archive/export"
            className="inline-flex items-center gap-1.5 px-3 py-1.5 text-xs font-medium text-white bg-[#1E3A8A] hover:bg-[#172554] rounded-lg"
          >
            <Download className="w-3.5 h-3.5" aria-hidden="true" />
            <span>Export JSONL</span>
          </a>

          {experiments.length > 0 && (
            <button
              onClick={handleClear}
              className="inline-flex items-center gap-1.5 px-3 py-1.5 text-xs font-medium text-red-700 border border-red-200 hover:bg-red-50 rounded-lg"
            >
              <Trash2 className="w-3.5 h-3.5" aria-hidden="true" />
              <span>Golește</span>
            </button>
          )}
        </div>
      </div>

      {loading ? (
        <div className="py-10 text-center text-xs text-slate-500">Se încarcă arhiva...</div>
      ) : filtered.length === 0 ? (
        <div className="py-12 text-center bg-[#F8FAFC] border border-slate-200 rounded-lg space-y-2">
          <div className="text-sm font-medium text-slate-900">Arhiva este goală</div>
          <p className="text-xs text-slate-500 max-w-md mx-auto">
            Executați un solver CDCL, un experiment de scalare, o căutare combinatorică sau o verificare Farkas pentru a înregistra automat rezultatele pe disc.
          </p>
        </div>
      ) : (
        <div className="overflow-x-auto">
          <table className="w-full text-left border-collapse text-xs">
            <thead>
              <tr className="border-b border-slate-200 text-slate-500 font-medium">
                <th className="py-2.5 pr-3">Timestamp</th>
                <th className="py-2.5 px-3">Categorie</th>
                <th className="py-2.5 px-3">Experiment & Note</th>
                <th className="py-2.5 px-3">Verdict</th>
                <th className="py-2.5 px-3">Hash intrare</th>
                <th className="py-2.5 pl-3 text-right">Audit</th>
              </tr>
            </thead>
            <tbody className="divide-y divide-slate-200">
              {filtered.map((exp) => (
                <tr key={exp.id} className="hover:bg-slate-50 align-top">
                  <td className="py-3 pr-3 font-mono text-[11px] text-slate-500 whitespace-nowrap tabular-nums">
                    {new Date(exp.timestamp).toLocaleString('ro-RO')}
                  </td>
                  <td className="py-3 px-3 font-mono text-[11px] text-slate-700 whitespace-nowrap">
                    {exp.category}
                  </td>
                  <td className="py-3 px-3 max-w-md">
                    <div className="font-semibold text-slate-900">{exp.title}</div>
                    <div className="text-slate-600 mt-0.5 leading-relaxed">{exp.notes}</div>
                  </td>
                  <td className="py-3 px-3 font-mono font-medium text-slate-900 whitespace-nowrap">
                    {exp.outcome}
                  </td>
                  <td className="py-3 px-3 font-mono text-[11px] text-slate-500 whitespace-nowrap">
                    {exp.inputHash.slice(0, 12)}…
                  </td>
                  <td className="py-3 pl-3 text-right whitespace-nowrap font-mono">
                    {exp.verifiedIndependently ? (
                      <span className="inline-flex items-center gap-1 text-emerald-700">
                        <CheckCircle2 className="w-3.5 h-3.5" aria-hidden="true" />
                        <span>VERIFICAT</span>
                      </span>
                    ) : (
                      <span className="inline-flex items-center gap-1 text-amber-700">
                        <AlertTriangle className="w-3.5 h-3.5" aria-hidden="true" />
                        <span>NEVERIFICAT</span>
                      </span>
                    )}
                  </td>
                </tr>
              ))}
            </tbody>
          </table>
        </div>
      )}
    </div>
  );
};
