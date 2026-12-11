export type ResolutionTraceStep =
  | { clause: number[]; axiom: true }
  | {
      clause: number[];
      axiom: false;
      left: number;
      right: number;
      pivot: number;
    };

export function verifyResolutionTrace(
  input: number[][],
  trace: ResolutionTraceStep[],
  width: number
): boolean {
  if (!Number.isSafeInteger(width) || width < 0)
    return false;

  const valid = (c: number[]) =>
    Array.isArray(c) &&
    c.every(x => Number.isSafeInteger(x) && x !== 0);

  const normalize = (c: number[]) =>
    [...new Set(c)].sort((a,b) => a-b);

  const key = (c: number[]) =>
    normalize(c).join(',');

  if (!input.every(valid)) return false;

  const axioms = new Set(input.map(key));
  const previous: number[][] = [];

  for (const step of trace) {
    if (!step || !valid(step.clause)) return false;

    const c = normalize(step.clause);
    const set = new Set(c);

    if (c.length > width) return false;
    if (c.some(x => set.has(-x))) return false;

    if (step.axiom === true) {
      if (!axioms.has(key(c))) return false;
    } else if (step.axiom === false) {
      const { left, right, pivot } = step;

      if (
        !Number.isSafeInteger(left) ||
        !Number.isSafeInteger(right) ||
        !Number.isSafeInteger(pivot) ||
        pivot === 0 ||
        left < 0 || right < 0 ||
        left === right ||
        left >= previous.length ||
        right >= previous.length
      ) return false;

      const a = previous[left];
      const b = previous[right];

      if (!a.includes(pivot) ||
          !b.includes(-pivot)) return false;

      const r = normalize([
        ...a.filter(x => x !== pivot),
        ...b.filter(x => x !== -pivot)
      ]);

      if (key(r) !== key(c)) return false;
    } else {
      return false;
    }

    previous.push(c);
  }

  return previous.length > 0 &&
    previous[previous.length - 1].length === 0;
}
