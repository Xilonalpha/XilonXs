import assert from 'node:assert/strict';
import {
  certifiedResolutionSearch as solve
} from '../src/core/certifiedResolutionEngine';

const xor = [
  [1,2], [-1,2],
  [1,-2], [-1,-2]
];

assert.equal(
  solve(xor, 2).status,
  'CERTIFIED_EXACT_MINIMUM'
);

assert.equal(solve(xor, 2).minimumWidth, 2);

assert.equal(
  solve(xor, 1).status,
  'CERTIFIED_LOWER_BOUND'
);

assert.equal(solve(xor, 1).lowerBound, 2);

assert.equal(solve([[]], 0).minimumWidth, 0);

assert.equal(
  solve([[1],[-1]], 1).minimumWidth, 1
);

assert.equal(
  solve(xor, 2, 1).status, 'UNKNOWN'
);

assert.equal(
  solve(xor, 2, 100, 1).status, 'UNKNOWN'
);

assert.throws(() => solve([[0]], 2));

assert.equal(
  solve([[1]], 3).status,
  'CERTIFIED_LOWER_BOUND'
);

console.log('Certified Resolution: 10/10 tests passed');
