import assert from 'node:assert/strict';
import {
  verifyResolutionTrace as verify,
  type ResolutionTraceStep
} from '../src/core/resolutionTraceVerifier';

const input = [[1], [-1]];

const trace: ResolutionTraceStep[] = [
  { clause: [1], axiom: true },
  { clause: [-1], axiom: true },
  {
    clause: [],
    axiom: false,
    left: 0,
    right: 1,
    pivot: 1
  }
];

assert.equal(verify(input, trace, 1), true);
assert.equal(verify(input, trace, 0), false);
assert.equal(verify(input, [], 1), false);
assert.equal(verify(input, trace.slice(0,2), 1), false);
assert.equal(verify([[1]], trace, 1), false);
assert.equal(verify([[0]], trace, 1), false);

for (const patch of [
  { pivot: 2 },
  { pivot: 0 },
  { left: -1 },
  { right: 2 },
  { right: 0 },
  { clause: [1] }
]) {
  const bad = structuredClone(trace);
  Object.assign(bad[2], patch);
  assert.equal(verify(input, bad, 1), false);
}

assert.equal(
  verify([[]], [{ clause: [], axiom: true }], 0),
  true
);

console.log('Resolution trace: 13/13 tests passed');
