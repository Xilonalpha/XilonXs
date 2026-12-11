import { exactResolutionWidth } from './exactResolutionWidth';

function normalize(c: number[]): number[] {
  return [...new Set(c)].sort((a, b) => a - b);
}

function key(c: number[]): string {
  return normalize(c).join(',');
}

export function verifyResolutionRefutation(
  input: number[][],
  proof: number[][],
  width: number
): boolean {
  if (!Number.isSafeInteger(width) || width < 0) return false;

  const valid = (c: number[]) =>
    c.every(x => Number.isSafeInteger(x) && x !== 0);

  if (!input.every(valid)) return false;

  const axioms = new Set(input.map(key));
  const previous: number[][] = [];

  for (const raw of proof) {
    if (!valid(raw)) return false;

    const c = normalize(raw);
    const target = key(c);

    if (c.length > width) return false;
    if (c.some(x => c.includes(-x))) return false;

    let accepted = axioms.has(target);

    for (let i = 0; !accepted && i < previous.length; i++) {
      for (let j = 0; !accepted && j < i; j++) {
        const a = previous[i];
        const b = previous[j];

        for (const pivot of a) {
          if (!b.includes(-pivot)) continue;

          const resolvent = normalize([
            ...a.filter(x => x !== pivot),
            ...b.filter(x => x !== -pivot)
          ]);

          if (key(resolvent) === target) {
            accepted = true;
            break;
          }
        }
      }
    }

    if (!accepted) return false;
    previous.push(c);
  }

  return previous.length > 0 &&
    previous[previous.length - 1].length === 0;
}

export function findMinimumResolutionWidth(
  input: number[][],
  maxWidth: number,
  maxClauses = 10000,
  maxPairs = 1000000
) {
  if (!Number.isSafeInteger(maxWidth) || maxWidth < 0) {
    throw new Error('Invalid maximum width');
  }

  const trials = [];

  for (let width = 0; width <= maxWidth; width++) {
    const r = exactResolutionWidth(
      input, width, maxClauses, maxPairs
    );

    trials.push({
      width,
      status: r.status,
      clausesGenerated: r.clausesGenerated,
      pairsExamined: r.pairsExamined
    });

    if (r.status === 'UNKNOWN') {
      return {
        status: 'UNKNOWN',
        minimumWidth: null,
        trials
      };
    }

    if (r.status === 'REFUTED') {
      const verified = verifyResolutionRefutation(
        input, r.proof ?? [], width
      );

      return {
        status: verified ? 'EXACT_MINIMUM' : 'INVALID_PROOF',
        minimumWidth: verified ? width : null,
        proof: r.proof,
        trials
      };
    }
  }

  return {
    status: 'NO_REFUTATION_WITHIN_LIMIT',
    minimumWidth: null,
    trials
  };
}
