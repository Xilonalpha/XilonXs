function normalize(c: number[]): number[] {
  return [...new Set(c)].sort((a,b) => a-b);
}

function key(c: number[]): string {
  return normalize(c).join(',');
}

function tautology(c: number[]): boolean {
  const s = new Set(c);
  return c.some(x => s.has(-x));
}

export function verifyWidthLowerBound(
  input: number[][],
  certificate: number[][],
  width: number,
  maxPairs = 1000000
) {
  const invalid = (reason: string) => ({
    status: 'INVALID' as const,
    verified: false,
    reason
  });

  if (!Number.isSafeInteger(width) || width < 0)
    return invalid('Invalid width');

  if (!Number.isSafeInteger(maxPairs) || maxPairs < 0)
    return invalid('Invalid budget');

  const valid = (c: number[]) =>
    c.every(x => Number.isSafeInteger(x) && x !== 0);

  if (!input.every(valid) || !certificate.every(valid))
    return invalid('Invalid literals');

  const clauses = certificate.map(normalize);
  const known = new Set(clauses.map(key));

  for (const c of clauses) {
    if (c.length === 0)
      return invalid('Empty clause present');

    if (c.length > width || tautology(c))
      return invalid('Invalid certificate clause');
  }

  for (const raw of input) {
    const c = normalize(raw);

    if (tautology(c)) continue;

    if (c.length <= width && !known.has(key(c)))
      return invalid('Missing input axiom');
  }


  let pairs = 0;

  // Independent index of all certificate clauses.
  const postings = new Map<number, number[]>();
  const sets = clauses.map(c => new Set(c));

  for (let i = 0; i < clauses.length; i++) {
    for (const lit of clauses[i]) {
      let bucket = postings.get(lit);
      if (!bucket) {
        bucket = [];
        postings.set(lit, bucket);
      }
      bucket.push(i);
    }
  }

  for (let i = 0; i < clauses.length; i++) {
    const a = clauses[i];
    const candidates = new Set<number>();

    for (const lit of a) {
      for (const j of postings.get(-lit) ?? []) {
        if (j >= i) break;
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

      const b = clauses[j];
      let pivot = 0;
      let conflicts = 0;

      for (const lit of a) {
        if (sets[j].has(-lit)) {
          pivot = lit;
          if (++conflicts > 1) break;
        }
      }

      // Multiple complementary pairs imply
      // every single-pivot resolvent is tautological.
      if (conflicts !== 1) continue;

      const r = normalize([
        ...a.filter(x => x !== pivot),
        ...b.filter(x => x !== -pivot)
      ]);

      if (r.length > width) continue;

      if (!known.has(key(r))) {
        return invalid('Missing resolvent: ' + key(r));
      }
    }
  }

  return {
    status: 'VERIFIED' as const,
    verified: true,
    reason: 'No resolution refutation of width <= ' + width,
    pairsExamined: pairs,
    minimumRefutationWidthLowerBound: width + 1
  };
}
