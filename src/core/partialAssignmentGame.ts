export type GameResult =
  | { status: 'UNKNOWN'; reason: string }
  | { status: 'REFUTABLE'; states: number }
  | {
      status: 'LOWER_BOUND';
      states: number;
      certificate: number[];
      lowerBound: number;
    };

export function solvePartialAssignmentGame(
  input: number[][],
  n: number,
  width: number,
  maxStates = 100000,
  maxWork = 20000000
): GameResult {
  if (
    !Number.isSafeInteger(n) || n < 0 || n > 20 ||
    !Number.isSafeInteger(width) || width < 0 ||
    !Number.isSafeInteger(maxStates) || maxStates < 1 ||
    !Number.isSafeInteger(maxWork) || maxWork < 1
  ) throw new Error('Invalid game parameters');

  if (!input.every(c => c.every(l =>
    Number.isSafeInteger(l) &&
    l !== 0 && Math.abs(l) <= n
  ))) throw new Error('Invalid literal');

  const clauses = input
    .map(c => [...new Set(c)])
    .filter(c => !c.some(l => c.includes(-l)))
    .filter(c => c.length <= width);

  const cap = Math.min(n, width + 1);
  const powers = Array.from(
    { length: n }, (_, i) => 3 ** i
  );

  const states: number[] = [];
  let exceeded = false;

  function enumerate(i: number, k: number, code: number) {
    if (exceeded) return;

    if (i === n) {
      if (states.length >= maxStates) {
        exceeded = true;
        return;
      }

      states.push(code);
      return;
    }

    enumerate(i + 1, k, code);

    if (k < cap) {
      enumerate(i + 1, k + 1, code + powers[i]);
      enumerate(i + 1, k + 1, code + 2 * powers[i]);
    }
  }

  enumerate(0, 0, 0);

  if (exceeded) return {
    status: 'UNKNOWN',
    reason: 'State budget exhausted'
  };

  const digit = (code: number, i: number) =>
    Math.floor(code / powers[i]) % 3;

  const won = new Set<number>();
  let work = 0;

  const unknown = (): GameResult => ({
    status: 'UNKNOWN',
    reason: 'Work budget exhausted'
  });

  for (const code of states) {
    for (const clause of clauses) {
      work += clause.length + 1;

      if (work > maxWork) return unknown();

      if (clause.every(l =>
        digit(code, Math.abs(l) - 1) ===
        (l > 0 ? 1 : 2)
      )) {
        won.add(code);
        break;
      }
    }
  }

  let changed = true;

  while (changed) {
    changed = false;

    for (const code of states) {
      if (++work > maxWork) return unknown();
      if (won.has(code)) continue;

      let count = 0;
      let losing = false;

      for (let i = 0; i < n; i++) {
        if (++work > maxWork) return unknown();

        const d = digit(code, i);

        if (d !== 0) {
          count++;

          if (won.has(code - d * powers[i])) {
            losing = true;
            break;
          }
        }
      }

      if (!losing && count < cap) {
        for (let i = 0; i < n; i++) {
          if (++work > maxWork) return unknown();

          if (
            digit(code, i) === 0 &&
            won.has(code + powers[i]) &&
            won.has(code + 2 * powers[i])
          ) {
            losing = true;
            break;
          }
        }
      }

      if (losing) {
        won.add(code);
        changed = true;
      }
    }

    if (won.has(0)) return {
      status: 'REFUTABLE',
      states: states.length
    };
  }

  return {
    status: 'LOWER_BOUND',
    states: states.length,
    certificate: states.filter(c => !won.has(c)),
    lowerBound: width + 1
  };
}
