import assert from 'node:assert/strict';
import { exactResolutionWidth } from '../src/core/exactResolutionWidth';

assert.equal(
  exactResolutionWidth([[1], [-1]], 1).status,
  'REFUTED'
);

assert.equal(
  exactResolutionWidth([[]], 0).status,
  'REFUTED'
);

assert.equal(
  exactResolutionWidth([[1, 2], [-1, 2]], 2).status,
  'NO_REFUTATION_AT_WIDTH'
);

const xor = [
  [1, 2], [-1, 2],
  [1, -2], [-1, -2]
];

assert.equal(
  exactResolutionWidth(xor, 1).status,
  'NO_REFUTATION_AT_WIDTH'
);

assert.equal(
  exactResolutionWidth(xor, 2).status,
  'REFUTED'
);

assert.equal(
  exactResolutionWidth(xor, 2, 1).status,
  'UNKNOWN'
);

assert.equal(
  exactResolutionWidth(xor, 2, 100, 1).status,
  'UNKNOWN'
);

assert.throws(
  () => exactResolutionWidth([[0]], 2)
);

console.log('Exact Resolution Width: 8/8 tests passed');
