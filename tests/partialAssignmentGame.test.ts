import assert from 'node:assert/strict';

import {
  solvePartialAssignmentGame
} from '../src/core/partialAssignmentGame';

import {
  verifyPartialAssignmentStrategy
} from '../src/core/partialAssignmentVerifier';

import {
  exactResolutionWidth
} from '../src/core/exactResolutionWidth';

let passed = 0;

function check(
  condition: boolean,
  label: string
) {
  assert.ok(condition, label);
  passed++;
}

const cases = [
  { f: [[1], [-1]], n: 1, w: 1 },
  { f: [[1, 2], [-1], [-2]], n: 2, w: 2 },
  { f: [[]], n: 0, w: 0 },
  { f: [[1]], n: 1, w: 1 },
  { f: [], n: 3, w: 2 },
  { f: [[1, -1]], n: 1, w: 1 },
  { f: [[1, 1], [-1]], n: 1, w: 1 }
];

for (const { f, n, w } of cases) {
  const g = solvePartialAssignmentGame(f, n, w);
  const r = exactResolutionWidth(f, w, 10000, 1000000);

  check(g.status !== 'UNKNOWN', 'Game completed');
  check(r.status !== 'UNKNOWN', 'Resolution completed');

  check(
    (g.status === 'REFUTABLE') ===
    (r.status === 'REFUTED'),
    'Game/Resolution agreement'
  );

  if (g.status === 'LOWER_BOUND') {
    check(
      verifyPartialAssignmentStrategy(
        f, n, w, g.certificate
      ),
      'Valid strategy'
    );
  }
}

const sat = solvePartialAssignmentGame([[1]], 2, 1);

assert.equal(sat.status, 'LOWER_BOUND');

if (sat.status === 'LOWER_BOUND') {
  const c = sat.certificate;

  for (const forged of [
    c.filter(x => x !== 0),
    [...c, 0],
    [...c, -1],
    [...c, 3 ** 2],
    [...c, 0.5],
    [0],
    [...new Set([...c, 1])]
  ]) {
    check(
      !verifyPartialAssignmentStrategy(
        [[1]], 2, 1, forged
      ),
      'Forged strategy rejected'
    );
  }
}

check(
  solvePartialAssignmentGame([], 10, 5, 1)
    .status === 'UNKNOWN',
  'State budget enforced'
);

check(
  solvePartialAssignmentGame([], 4, 2, 1000, 1)
    .status === 'UNKNOWN',
  'Work budget enforced'
);

let seed = 93751;

function random(n: number) {
  seed = (
    Math.imul(seed, 1664525) + 1013904223
  ) >>> 0;

  return seed % n;
}

let differential = 0;

for (let t = 0; t < 500; t++) {
  const n = 1 + random(5);
  const f: number[][] = [];

  const count = 1 + random(12);

  for (let i = 0; i < count; i++) {
    const clause = new Set<number>();
    const length = 1 + random(n);

    for (let j = 0; j < length; j++) {
      const v = 1 + random(n);
      const l = random(7) < 3 ? v : -v;

      if (!clause.has(-l)) clause.add(l);
    }

    f.push([...clause]);
  }

  for (let w = 0; w <= n; w++) {
    const g = solvePartialAssignmentGame(f, n, w);
    const r = exactResolutionWidth(
      f, w, 10000, 1000000
    );

    check(g.status !== 'UNKNOWN', 'Game completed');
    check(r.status !== 'UNKNOWN', 'Resolution completed');

    check(
      (g.status === 'REFUTABLE') ===
      (r.status === 'REFUTED'),
      'Differential agreement'
    );

    if (g.status === 'LOWER_BOUND') {
      check(
        verifyPartialAssignmentStrategy(
          f, n, w, g.certificate
        ),
        'Independent strategy replay'
      );
    }

    differential++;
  }
}

console.log(JSON.stringify({
  status: 'PASS',
  passed,
  differential,
  randomFormulas: 500
}, null, 2));
