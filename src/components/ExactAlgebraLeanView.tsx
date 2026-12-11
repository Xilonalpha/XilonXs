import React, { useState } from 'react';
import { Play, CheckCircle2, ShieldCheck } from 'lucide-react';
import type { ExactLinearConstraint } from '../engine/exactAlgebraAndSmt';

interface FarkasResponse {
  inputHash: string;
  result: {
    status: 'FEASIBLE' | 'INFEASIBLE_FARKAS';
    witnessX: string[] | null;
    farkasMultiplierY: string[] | null;
    primalVerification: {
      verified: boolean;
      reason: string;
    } | null;
    farkasVerification: {
      verified: boolean;
      yNonNegative: boolean;
      yTA_nonNegative: boolean;
      yTb_negative: boolean;
      yTb_value: string;
      reason: string;
    } | null;
    explanation: string;
  };
  pythonCrossCheck?: {
    executed: boolean;
    verified?: boolean;
    reason?: string;
  };
}

const PRESET_INFEASIBLE: ExactLinearConstraint[] = [
  { coeffs: [2, 3], rhs: 6 },     // 2x1 + 3x2 <= 6
  { coeffs: [-1, -1], rhs: -4 },  // -x1 - x2 <= -4  (i.e. x1 + x2 >= 4)
  { coeffs: [1, -1], rhs: 1 },    // x1 - x2 <= 1
];

const PRESET_FEASIBLE: ExactLinearConstraint[] = [
  { coeffs: [2, 1], rhs: 8 },
  { coeffs: [-1, -1], rhs: -2 },
  { coeffs: [-1, 2], rhs: 5 },
];

export const ExactAlgebraLeanView: React.FC = () => {
  const [constraints, setConstraints] = useState<ExactLinearConstraint[]>(PRESET_INFEASIBLE);
  const [loading, setLoading] = useState<boolean>(false);
  const [farkasRes, setFarkasRes] = useState<FarkasResponse | null>(null);
  const [error, setError] = useState<string | null>(null);

  const handleRunFarkas = async () => {
    setLoading(true);
    setError(null);
    try {
      const res = await fetch('/api/research/farkas-exact', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          numVars: 2,
          constraints,
          saveToArchive: true,
          title: `Audit exact ℚ (${constraints.length} inegalități)`,
        }),
      });
      const data = await res.json();
      if (!res.ok) throw new Error(data.error || 'Eroare la calculul exact');
      setFarkasRes(data);
    } catch (e) {
      setError((e as Error).message);
    } finally {
      setLoading(false);
    }
  };

  const updateCoeff = (rowIdx: number, colIdx: number, val: number) => {
    setConstraints((prev) =>
      prev.map((c, idx) =>
        idx === rowIdx
          ? { ...c, coeffs: c.coeffs.map((x, j) => (j === colIdx ? val : x)) }
          : c
      )
    );
  };

  const updateRhs = (rowIdx: number, val: number) => {
    setConstraints((prev) =>
      prev.map((c, idx) => (idx === rowIdx ? { ...c, rhs: val } : c))
    );
  };

  return (
    <div className="space-y-8">
      <section className="bg-white border border-slate-200 rounded-xl p-6 space-y-6">
        <div className="flex flex-wrap items-center justify-between gap-4 pb-4 border-b border-slate-200">
          <div>
            <h1 className="font-serif text-2xl font-semibold text-slate-900">
              Aritmetică Rațională Exactă ℚ și Certificate Farkas (Fără virgulă mobilă)
            </h1>
            <p className="text-xs text-slate-600 mt-1">
              Decide fezabilitatea sistemelor Ax ≤ b, x ≥ 0 în aritmetică exactă BigInt: emite fie punctul rațional x ∈ ℚⁿ, fie multiplicatorul dual Farkas y ≥ 0 cu yᵀA ≥ 0 și yᵀb &lt; 0.
            </p>
          </div>
          <div className="flex gap-2">
            <button
              onClick={() => {
                setConstraints(PRESET_INFEASIBLE);
                setFarkasRes(null);
              }}
              className="px-3 py-1.5 text-xs font-medium text-slate-700 bg-slate-100 hover:bg-slate-200 rounded-lg"
            >
              Sistem infezabil
            </button>
            <button
              onClick={() => {
                setConstraints(PRESET_FEASIBLE);
                setFarkasRes(null);
              }}
              className="px-3 py-1.5 text-xs font-medium text-slate-700 bg-slate-100 hover:bg-slate-200 rounded-lg"
            >
              Sistem fezabil
            </button>
          </div>
        </div>

        <div className="grid grid-cols-1 lg:grid-cols-12 gap-6 items-start">
          {/* Editable Exact Constraints */}
          <div className="lg:col-span-6 space-y-4">
            <div className="text-xs font-semibold text-slate-900">
              Sistem liniar (x₁ ≥ 0, x₂ ≥ 0):
            </div>
            <div className="space-y-2.5">
              {constraints.map((c, i) => (
                <div
                  key={i}
                  className="flex flex-wrap items-center gap-2 bg-[#F8FAFC] p-3 rounded-lg border border-slate-200 font-mono text-xs"
                >
                  <span className="text-slate-400 w-6">R{i + 1}:</span>
                  <input
                    type="number"
                    value={String(c.coeffs[0])}
                    onChange={(e) => updateCoeff(i, 0, Number(e.target.value) || 0)}
                    className="w-16 bg-white border border-slate-300 rounded px-2 py-1 text-right tabular-nums"
                    aria-label={`Coeficient x1 rand ${i + 1}`}
                  />
                  <span>· x₁ +</span>
                  <input
                    type="number"
                    value={String(c.coeffs[1])}
                    onChange={(e) => updateCoeff(i, 1, Number(e.target.value) || 0)}
                    className="w-16 bg-white border border-slate-300 rounded px-2 py-1 text-right tabular-nums"
                    aria-label={`Coeficient x2 rand ${i + 1}`}
                  />
                  <span>· x₂ ≤</span>
                  <input
                    type="number"
                    value={String(c.rhs)}
                    onChange={(e) => updateRhs(i, Number(e.target.value) || 0)}
                    className="w-16 bg-white border border-slate-300 rounded px-2 py-1 text-right tabular-nums"
                    aria-label={`Termen liber b rand ${i + 1}`}
                  />
                </div>
              ))}
            </div>

            <button
              onClick={handleRunFarkas}
              disabled={loading}
              className="inline-flex items-center gap-2 px-4 py-2.5 text-xs font-medium text-white bg-[#1E3A8A] hover:bg-[#172554] disabled:opacity-50 rounded-lg transition-colors"
            >
              <Play className="w-3.5 h-3.5" aria-hidden="true" />
              <span>{loading ? 'Se calculează în ℚ...' : 'Calculează certificat exact în ℚ'}</span>
            </button>
            {error && <div className="text-xs text-red-700">{error}</div>}
          </div>

          {/* Exact Certificate Output */}
          <div className="lg:col-span-6">
            {!farkasRes ? (
              <div className="bg-[#F8FAFC] border border-slate-200 rounded-lg p-6 text-xs text-slate-600">
                Rulați solverul rațional pentru a obține fie martorul primal x ∈ ℚ², fie certificatul dual Farkas y ∈ ℚᵐ verificat exact.
              </div>
            ) : (
              <div className="bg-[#F8FAFC] border border-slate-200 rounded-lg p-5 space-y-4 text-xs">
                <div className="flex items-center gap-2 font-semibold text-sm text-slate-900 pb-3 border-b border-slate-200">
                  {farkasRes.result.status === 'FEASIBLE' ? (
                    <CheckCircle2 className="w-4 h-4 text-emerald-700" aria-hidden="true" />
                  ) : (
                    <ShieldCheck className="w-4 h-4 text-[#1E3A8A]" aria-hidden="true" />
                  )}
                  <span>
                    Verdict exact ℚ:{' '}
                    {farkasRes.result.status === 'FEASIBLE'
                      ? 'SISTEM FEZABIL'
                      : 'INFEZABIL (Certificat Farkas emis)'}
                  </span>
                </div>

                {farkasRes.result.witnessX && (
                  <div className="bg-white p-3.5 rounded border border-slate-200 font-mono">
                    x* = ({farkasRes.result.witnessX.join(', ')})
                  </div>
                )}

                {farkasRes.result.farkasMultiplierY && farkasRes.result.farkasVerification && (
                  <div className="space-y-2.5">
                    <div className="bg-white p-3.5 rounded border border-slate-200 font-mono">
                      y* = ({farkasRes.result.farkasMultiplierY.join(', ')})
                    </div>
                    <dl className="grid grid-cols-3 gap-2 font-mono text-[11px]">
                      <div className="bg-white p-2 rounded border border-slate-200">
                        <dt className="text-slate-500">y ≥ 0</dt>
                        <dd className="font-semibold text-emerald-700">
                          {farkasRes.result.farkasVerification.yNonNegative ? 'ADEVĂRAT' : 'FALS'}
                        </dd>
                      </div>
                      <div className="bg-white p-2 rounded border border-slate-200">
                        <dt className="text-slate-500">yᵀA ≥ 0</dt>
                        <dd className="font-semibold text-emerald-700">
                          {farkasRes.result.farkasVerification.yTA_nonNegative ? 'ADEVĂRAT' : 'FALS'}
                        </dd>
                      </div>
                      <div className="bg-white p-2 rounded border border-slate-200">
                        <dt className="text-slate-500">yᵀb &lt; 0</dt>
                        <dd className="font-semibold text-emerald-700">
                          {farkasRes.result.farkasVerification.yTb_value}
                        </dd>
                      </div>
                    </dl>
                  </div>
                )}

                <p className="text-slate-600 leading-relaxed">{farkasRes.result.explanation}</p>
                {farkasRes.pythonCrossCheck?.executed && (
                  <p className="font-mono text-[11px] text-emerald-800 pt-2 border-t border-slate-200">
                    {farkasRes.pythonCrossCheck.reason}
                  </p>
                )}
              </div>
            )}
          </div>
        </div>
      </section>
    </div>
  );
};
