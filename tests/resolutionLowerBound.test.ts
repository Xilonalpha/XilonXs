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
  'VERIFIED'
);

assert.equal(
  verify([[1,2],[-1,2]],
    [[1,2],[-1,2],[2]], 2).verified,
  true
);


// Real budget exhaustion.
assert.equal(
  verify([[1,2],[-1,2]],
    [[1,2],[-1,2],[2]], 2, 0).status,
  'UNKNOWN'
);

// Missing non-tautological resolvent.
assert.equal(
  verify([[1,2],[-1,2]],
    [[1,2],[-1,2]], 2).status,
  'INVALID'
);

// Multiple complementary literals.
assert.equal(
  verify([[1,2],[-1,-2]],
    [[1,2],[-1,-2]], 2).status,
  'VERIFIED'
);

// No complementary literals.
assert.equal(
  verify([[1],[2],[3]],
    [[1],[2],[3]], 1, 0).status,
  'VERIFIED'
);

// Exact sufficient pair budget.
assert.equal(
  verify([[1,2],[-1,2]],
    [[1,2],[-1,2],[2]], 2, 1).status,
  'VERIFIED'
);

console.log('Resolution lower bound: 15/15 tests passed');

