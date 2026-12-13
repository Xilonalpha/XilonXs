export function verifyCompactSaturation(
  input: number[][],
  certificate: number[][],
  width: number,
  maxPairs = 2000000
) {
  const invalid = (reason: string) => ({
    status: 'INVALID' as const,
    verified: false,
    reason
  });

  if (!Number.isSafeInteger(width) || width < 0 ||
      !Number.isSafeInteger(maxPairs) || maxPairs < 0) {
    return invalid('Invalid limits');
  }

  const valid = (c: number[]) =>
    Array.isArray(c) &&
    c.every(x => Number.isSafeInteger(x) && x !== 0);

  if (!input.every(valid) || !certificate.every(valid)) {
    return invalid('Invalid literals');
  }

  const normalize = (c: number[]) =>
    [...new Set(c)].sort((a,b) => a-b);

  const tautology = (c: number[]) => {
    const s = new Set(c);
    return c.some(x => s.has(-x));
  };

  const clauses = certificate.map(normalize);
  const known = new Set(clauses.map(c => c.join(',')));

  for (const c of clauses) {
    if (!c.length || c.length > width || tautology(c)) {
      return invalid('Invalid certificate clause');
    }
  }

  function covered(raw: number[]): boolean {
    const c = normalize(raw);

    if (known.has(c.join(','))) return true;

    const target = new Set(c);

    return clauses.some(a =>
      a.length <= c.length &&
      a.every(x => target.has(x))
    );
  }

  for (const raw of input) {
    const c = normalize(raw);

    if (c.length <= width &&
        !tautology(c) && !covered(c)) {
      return invalid('Uncovered axiom');
    }
  }

  let pairs = 0;
  const index = new Map<number, number[]>();
  const sets = clauses.map(c => new Set(c));

  for (let i = 0; i < clauses.length; i++) {
    const a = clauses[i];
    const candidates = new Set<number>();

    for (const lit of a) {
      for (const j of index.get(-lit) ?? []) {
        candidates.add(j);
      }
    }

    for (const j of candidates) {
      if (++pairs > maxPairs) {
        return {
          status: 'UNKNOWN' as const,
          verified: false,
          reason: 'Pair budget exceeded'
        };
      }

      const conflicts = a.filter(
        x => sets[j].has(-x)
      );

      if (conflicts.length !== 1) continue;

      const pivot = conflicts[0];

      const r = normalize([
        ...a.filter(x => x !== pivot),
        ...clauses[j].filter(x => x !== -pivot)
      ]);

      if (r.length > width) continue;

      if (!covered(r)) {
        return invalid('Uncovered resolvent: ' + r.join(','));
      }
    }

    for (const lit of a) {
      const bucket = index.get(lit) ?? [];
      bucket.push(i);
      index.set(lit, bucket);
    }
  }

  return {
    status: 'VERIFIED' as const,
    verified: true,
    pairsExamined: pairs,
    minimumRefutationWidthLowerBound: width + 1
  };
}
