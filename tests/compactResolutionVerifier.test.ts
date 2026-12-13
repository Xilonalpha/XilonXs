import assert from 'node:assert/strict';
import {
  verifyCompactSaturation as verify
} from '../src/core/compactResolutionVerifier';

assert.equal(
  verify([[1,2]], [[1]], 2).verified, true
);

assert.equal(
  verify([[1,2]], [], 2).verified, false
);

assert.equal(
  verify([[1],[-1]], [[1],[-1]], 1).verified, false
);

assert.equal(
  verify([[1,2],[-1,2]], [[2]], 2).verified, true
);

assert.equal(
  verify([[1,2],[-1,2]],
    [[1,2],[-1,2]], 2).verified, false
);

assert.equal(
  verify([[1,2],[-1,-2]],
    [[1,2],[-1,-2]], 2).verified, true
);

assert.equal(
  verify([], [[]], 2).verified, false
);

assert.equal(
  verify([[0]], [], 2).verified, false
);

assert.equal(
  verify([[1,2],[-1,2]],
    [[1,2],[-1,2]], 2, 0).status, 'UNKNOWN'
);

assert.equal(
  verify([[1],[2]], [[1],[2]], 1, 0).verified, true
);

assert.equal(
  verify([[1,2],[-1,2]], [[1]], 2).verified, false
);

assert.equal(
  verify([[]], [], 0).verified, false
);

console.log('Compact saturation: 12/12 tests passed');
