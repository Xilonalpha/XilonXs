import assert from 'node:assert/strict';
import {
  verifyWidthLowerBound as verify
} from '../src/core/resolutionLowerBound';

const xor = [
  [1,2], [-1,2],
  [1,-2], [-1,-2]
];

assert.equal(verify(xor, [], 1).verified, true);

assert.equal(verify(xor, xor, 2).verified, false);

assert.equal(
  verify([[1],[-1]], [[1],[-1]], 1).verified,
  false
);

assert.equal(
  verify([[1]], [[1]], 1).verified,
  true
);

assert.equal(
  verify([[1]], [], 1).verified,
  false
);

assert.equal(verify([[]], [], 0).verified, false);

assert.equal(verify([], [[]], 1).verified, false);

assert.equal(verify([[0]], [], 1).verified, false);

assert.equal(
  verify([[1],[2]], [[1],[2]], 1, 0).status,
  'UNKNOWN'
);

assert.equal(
  verify([[1,2],[-1,2]],
    [[1,2],[-1,2],[2]], 2).verified,
  true
);

console.log('Resolution lower bound: 10/10 tests passed');
