import type { ResolutionTraceStep } from './resolutionTraceVerifier';

export interface ResolutionWidthResult {
  status: 'REFUTED' | 'NO_REFUTATION_AT_WIDTH' | 'UNKNOWN';
  width: number;
  clausesGenerated: number;
  activeClauses?: number;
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
  const active: boolean[] = [];
  const activeIds = new Set<number>();
  const backwardEnabled =
    process.env.XILON_SUBSUMPTION === '1' &&
    process.env.XILON_BACKWARD_SUBSUMPTION === '1';

  const activeLiteralIndex = new Map<number, Set<number>>();

  function deactivate(id: number): void {
    active[id] = false;
    activeIds.delete(id);
    for (const lit of clauses[id]) {
      activeLiteralIndex.get(lit)?.delete(id);
    }
  }

  function removeSupersets(c: number[]): void {
    if (!backwardEnabled) return;

    if (!c.length) {
      for (const id of activeIds) deactivate(id);
      return;
    }

    let candidates = activeLiteralIndex.get(c[0]);

    for (const lit of c) {
      const bucket = activeLiteralIndex.get(lit);
      if (!bucket) return;
      if (!candidates || bucket.size < candidates.size) {
        candidates = bucket;
      }
    }

    if (!candidates) return;

    for (const id of candidates) {
      const old = clauses[id];
      if (old.length > c.length &&
          c.every(lit => old.includes(lit))) {
        deactivate(id);
      }
    }
  }
  
  const maxHistoricalClauses = Math.min(
    Number.MAX_SAFE_INTEGER,
    maxClauses * 8
  );

  function clauseBudgetExceeded(): boolean {
    if (!backwardEnabled) {
      return clauses.length >= maxClauses;
    }

    return activeIds.size >= maxClauses ||
      clauses.length >= maxHistoricalClauses;
  }

  let pairs = 0;


  const subsumptionEnabled =
    process.env.XILON_SUBSUMPTION === '1';

  function hasSubclause(c: number[]): boolean {
    function visit(start: number, sub: number[]): boolean {
      if (sub.length < c.length &&
          seen.has(sub.join(','))) {
        return true;
      }

      for (let i = start; i < c.length; i++) {
        sub.push(c[i]);
        const found = visit(i + 1, sub);
        sub.pop();

        if (found) return true;
      }

      return false;
    }

    return visit(0, []);
  }


  const result = (
    status: ResolutionWidthResult['status']
  ): ResolutionWidthResult => ({
    status,
    width,
    clausesGenerated: clauses.length,
    activeClauses: activeIds.size,
    pairsExamined: pairs,
    proof: status === 'REFUTED' ? clauses : null,
    trace: status === 'REFUTED' ? trace : null,
    saturationCertificate:
      status === 'NO_REFUTATION_AT_WIDTH'
      ? (backwardEnabled
          ? clauses.filter((_, id) => active[id])
          : clauses)
      : null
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

    if (subsumptionEnabled && hasSubclause(c)) {
      return false;
    }

    removeSupersets(c);

    const id = clauses.length;
    seen.add(key);
    clauses.push(c);
    active.push(true);
    activeIds.add(id);

    if (backwardEnabled) {
      for (const lit of c) {
        const bucket =
          activeLiteralIndex.get(lit) ?? new Set<number>();
        bucket.add(id);
        activeLiteralIndex.set(lit, bucket);
      }
    }
    trace.push(origin
      ? { clause: c, axiom: false, ...origin }
      : { clause: c, axiom: true });
    return true;
  }

  for (const c of input) {
    add(c);
    if (seen.has('')) return result('REFUTED');
    if (clauseBudgetExceeded()) {
      return result('UNKNOWN');
    }
  }

  const literalIndex = new Map<number, number[]>();

  for (let i = 0; i < clauses.length; i++) {
    if (!active[i]) continue;
    const candidates = new Set<number>();

    for (const lit of clauses[i]) {
      for (const j of literalIndex.get(-lit) ?? []) {
        if (active[j]) candidates.add(j);
      }
    }

    for (const lit of clauses[i]) {
      const bucket = literalIndex.get(lit) ?? [];
      bucket.push(i);
      literalIndex.set(lit, bucket);
    }

    for (const j of [...candidates].sort((a,b) => a-b)) {
      if (!active[i]) break;
      if (!active[j]) continue;

      if (++pairs > maxPairs) {
        return result('UNKNOWN');
      }


      const a = clauses[i];
      const b = clauses[j];
      const bs = new Set(b);

      let pivot = 0;
      let conflicts = 0;

      for (const lit of a) {
        if (bs.has(-lit)) {
          pivot = lit;
          if (++conflicts > 1) break;
        }
      }

      // Multiple conflicts produce only tautologies.
      if (conflicts !== 1) continue;

      const resolvent = new Set<number>();

      for (const lit of a) {
        if (lit !== pivot) resolvent.add(lit);
      }

      for (const lit of b) {
        if (lit !== -pivot) resolvent.add(lit);
      }

      if (resolvent.size > width) continue;

      add([...resolvent], {
        left: i,
        right: j,
        pivot
      });

      if (seen.has('')) return result('REFUTED');

      if (clauseBudgetExceeded()) {
        return result('UNKNOWN');
      }
    }
  }

  return result('NO_REFUTATION_AT_WIDTH');
}
