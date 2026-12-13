export interface FourierInstance {
  edges: Array<[number, number]>;
  charges: number[];
  cnf: {
    numVars: number;
    clauses: number[][];
  };
}

export function verifyFourierStructure(
  instance: FourierInstance
) {
  const { edges, charges, cnf } = instance;

  const fail = (reason: string) => ({
    verified: false,
    reason
  });

  const n = charges.length;

  if (n === 0 || cnf.numVars !== edges.length) {
    return fail('Invalid dimensions');
  }

  if (!charges.every(c => c === 0 || c === 1)) {
    return fail('Invalid charges');
  }

  const adj: number[][] =
    Array.from({ length: n }, () => []);

  for (let i = 0; i < edges.length; i++) {
    const [u, v] = edges[i];

    if (
      !Number.isSafeInteger(u) ||
      !Number.isSafeInteger(v) ||
      u < 0 || v < 0 ||
      u >= n || v >= n ||
      u === v
    ) {
      return fail('Invalid edge');
    }

    adj[u].push(i + 1);
    adj[v].push(i + 1);
  }

  const expected = new Map<string, number>();

  const key = (c: number[]) =>
    [...c].sort((a, b) => a - b).join(',');

  for (let v = 0; v < n; v++) {
    const incident = adj[v];

    if (incident.length > 16) {
      return fail('Degree verification budget exceeded');
    }

    for (
      let mask = 0;
      mask < 2 ** incident.length;
      mask++
    ) {
      let parity = 0;
      const clause: number[] = [];

      for (let j = 0; j < incident.length; j++) {
        const bit = (mask >> j) & 1;
        parity ^= bit;

        clause.push(
          bit ? -incident[j] : incident[j]
        );
      }

      if (parity !== charges[v]) {
        const k = key(clause);
        expected.set(k, (expected.get(k) ?? 0) + 1);
      }
    }
  }

  for (const clause of cnf.clauses) {
    if (!clause.every(x =>
      Number.isSafeInteger(x) &&
      x !== 0 &&
      Math.abs(x) <= cnf.numVars
    )) {
      return fail('Invalid literal');
    }

    const k = key(clause);
    const count = expected.get(k) ?? 0;

    if (count === 0) {
      return fail('Unexpected CNF clause');
    }

    if (count === 1) expected.delete(k);
    else expected.set(k, count - 1);
  }

  if (expected.size !== 0) {
    return fail('Missing parity clauses');
  }

  const odd = charges.reduce(
    (a, b) => a ^ b, 0
  ) === 1;

  if (!odd) {
    return fail('No odd-charge contradiction');
  }

  return {
    verified: true,
    reason: 'Exact CNF correspondence and edge pairing',
    vertices: n,
    edges: edges.length,
    lhsProduct: 1,
    rhsProduct: -1
  };
}
