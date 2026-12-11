import assert from 'node:assert/strict';
import {
  verifyResolutionRefutation,
  findMinimumResolutionWidth
} from '../src/core/resolutionWidthVerifier';

const xor = [
  [1, 2], [-1, 2],
  [1, -2], [-1, -2]
];

assert.equal(
  verifyResolutionRefutation(
    [[1], [-1]], [[1], [-1], []], 1
  ), true
);

assert.equal(
  verifyResolutionRefutation([[1]], [[1], []], 1),
  false
);

assert.equal(
  verifyResolutionRefutation([[1]], [[2], []], 1),
  false
);

assert.equal(
  verifyResolutionRefutation([[]], [[]], 0),
  true
);

assert.equal(
  verifyResolutionRefutation(
    [[1], [-1]], [[1], [-1], []], 0
  ), false
);

const r = findMinimumResolutionWidth(xor, 3);

assert.equal(r.status, 'EXACT_MINIMUM');
assert.equal(r.minimumWidth, 2);

assert.equal(
  findMinimumResolutionWidth(xor, 3, 1).status,
  'UNKNOWN'
);

assert.equal(
  findMinimumResolutionWidth([[1]], 2).status,
  'NO_REFUTATION_WITHIN_LIMIT'
);

assert.equal(
  verifyResolutionRefutation([[0]], [[]], 1),
  false
);

console.log('Resolution verifier: 10/10 tests passed');
