import type { ResolutionTraceStep } from './resolutionTraceVerifier';

export interface ResolutionWidthResult {
  status: 'REFUTED' | 'NO_REFUTATION_AT_WIDTH' | 'UNKNOWN';
  width: number;
  clausesGenerated: number;
  pairsExamined: number;
  proof: number[][] | null;
  trace: ResolutionTraceStep[] | null;
  saturationCertificate: number[][] | null;
}

export function exactResolutionWidth(
  input: number[][],
  width: number,
  maxClauses = 10000,
  maxPairs = 1000000
): ResolutionWidthResult {
  if (!Number.isSafeInteger(width) || width < 0 ||
      !Number.isSafeInteger(maxClauses) || maxClauses < 1 ||
      !Number.isSafeInteger(maxPairs) || maxPairs < 1) {
    throw new Error('Invalid resolution limits');
  }

  const clauses: number[][] = [];
  const trace: ResolutionTraceStep[] = [];
  const seen = new Set<string>();
  let pairs = 0;

  const result = (
    status: ResolutionWidthResult['status']
  ): ResolutionWidthResult => ({
    status,
    width,
    clausesGenerated: clauses.length,
    pairsExamined: pairs,
    proof: status === 'REFUTED' ? clauses : null,
    trace: status === 'REFUTED' ? trace : null,
    saturationCertificate:
      status === 'NO_REFUTATION_AT_WIDTH'
        ? clauses : null
  });

  function add(raw: number[], origin?: {
    left: number; right: number; pivot: number
  }): boolean {
    if (raw.some(x => !Number.isSafeInteger(x) || x === 0)) {
      throw new Error('Invalid literal');
    }

    const set = new Set(raw);
    for (const x of set) {
      if (set.has(-x)) return false;
    }

    const c = [...set].sort((a, b) => a - b);
    if (c.length > width) return false;

    const key = c.join(',');
    if (seen.has(key)) return false;

    seen.add(key);
    clauses.push(c);
    trace.push(origin
      ? { clause: c, axiom: false, ...origin }
      : { clause: c, axiom: true });
    return true;
  }

  for (const c of input) {
    add(c);
    if (seen.has('')) return result('REFUTED');
    if (clauses.length >= maxClauses) {
      return result('UNKNOWN');
    }
  }

  const literalIndex = new Map<number, number[]>();

  for (let i = 0; i < clauses.length; i++) {
    const candidates = new Set<number>();

    for (const lit of clauses[i]) {
      for (const j of literalIndex.get(-lit) ?? []) {
        candidates.add(j);
      }
    }

    for (const lit of clauses[i]) {
      const bucket = literalIndex.get(lit) ?? [];
      bucket.push(i);
      literalIndex.set(lit, bucket);
    }

    for (const j of [...candidates].sort((a,b) => a-b)) {
      if (++pairs > maxPairs) {
        return result('UNKNOWN');
      }

      const a = clauses[i];
      const b = clauses[j];
      const bs = new Set(b);

      for (const pivot of a) {
        if (!bs.has(-pivot)) continue;

        add([
          ...a.filter(x => x !== pivot),
          ...b.filter(x => x !== -pivot)
        ], { left: i, right: j, pivot });

        if (seen.has('')) return result('REFUTED');

        if (clauses.length >= maxClauses) {
          return result('UNKNOWN');
        }
      }
    }
  }

  return result('NO_REFUTATION_AT_WIDTH');
}
