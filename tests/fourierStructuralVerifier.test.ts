import assert from 'node:assert/strict';

import {
  generateTseitinCnf
} from '../src/engine/combinatorialGenerators';

import {
  verifyFourierStructure
} from '../src/core/fourierStructuralVerifier';

let passed = 0;

for (const topology of [
  'ladder',
  'circulant',
  'twisted'
] as const) {
  for (const n of [4, 6, 8, 10, 20, 40]) {
    const good = generateTseitinCnf(
      n, true, topology
    );

    assert.equal(
      verifyFourierStructure(good).verified,
      true
    );
    passed++;

    const sat = generateTseitinCnf(
      n, false, topology
    );

    assert.equal(
      verifyFourierStructure(sat).verified,
      false
    );
    passed++;

    const missing = structuredClone(good);
    missing.cnf.clauses.pop();

    assert.equal(
      verifyFourierStructure(missing).verified,
      false
    );
    passed++;

    const forged = structuredClone(good);
    forged.cnf.clauses[0][0] *= -1;

    assert.equal(
      verifyFourierStructure(forged).verified,
      false
    );
    passed++;

    const badEdge = structuredClone(good);
    badEdge.edges[0] = [0, 0];

    assert.equal(
      verifyFourierStructure(badEdge).verified,
      false
    );
    passed++;
  }
}

console.log(
  `FOURIER_STRUCTURAL: ${passed}/90 PASSED`
);
