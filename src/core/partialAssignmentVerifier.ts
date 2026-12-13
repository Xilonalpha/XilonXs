export function verifyPartialAssignmentStrategy(
  input: number[][],
  n: number,
  width: number,
  certificate: number[]
): boolean {
  if (
    !Number.isSafeInteger(n) || n < 0 || n > 20 ||
    !Number.isSafeInteger(width) || width < 0 ||
    !Array.isArray(certificate)
  ) return false;

  if (!Array.isArray(input) ||
      !input.every(c =>
        Array.isArray(c) &&
        c.every(l =>
          Number.isSafeInteger(l) &&
          l !== 0 && Math.abs(l) <= n
        )
      )) return false;

  const clauses = input
    .map(c => [...new Set(c)])
    .filter(c => !c.some(l => c.includes(-l)))
    .filter(c => c.length <= width);

  const allowed = new Set(certificate);

  if (
    allowed.size !== certificate.length ||
    !allowed.has(0)
  ) return false;

  const powers = Array.from(
    { length: n }, (_, i) => 3 ** i
  );

  const cap = Math.min(n, width + 1);

  for (const code of allowed) {
    if (
      !Number.isSafeInteger(code) ||
      code < 0 || code >= 3 ** n
    ) return false;

    const assignment: number[] = [];
    let remaining = code;

    for (let i = 0; i < n; i++) {
      assignment.push(remaining % 3);
      remaining = Math.floor(remaining / 3);
    }

    const count = assignment.filter(
      x => x !== 0
    ).length;

    if (count > cap) return false;

    for (const clause of clauses) {
      if (clause.every(l =>
        assignment[Math.abs(l) - 1] ===
        (l > 0 ? 1 : 2)
      )) return false;
    }

    for (let i = 0; i < n; i++) {
      const d = assignment[i];

      if (d !== 0) {
        if (!allowed.has(code - d * powers[i]))
          return false;
      } else if (count < cap) {
        if (
          !allowed.has(code + powers[i]) &&
          !allowed.has(code + 2 * powers[i])
        ) return false;
      }
    }
  }

  return true;
}
