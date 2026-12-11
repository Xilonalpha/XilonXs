import assert from 'node:assert/strict';
import {
  verifyWithZ3,
  verifyWithCvc5,
  getExternalToolVersion,
} from '../src/core/externalVerifiers';

const cases = [
  {
    name: 'UNSAT_WITHOUT_MODEL',
    source: `
(declare-const x Bool)
(assert x)
(assert (not x))
(check-sat)
`,
    expected: 'UNSAT',
  },
  {
    name: 'UNSAT_WITH_MODEL_REQUEST',
    source: `
(declare-const x Bool)
(assert x)
(assert (not x))
(check-sat)
(get-model)
`,
    expected: 'UNSAT',
  },
  {
    name: 'SAT_WITH_MODEL_REQUEST',
    source: `
(declare-const x Bool)
(assert x)
(check-sat)
(get-model)
`,
    expected: 'SAT',
  },
  {
    name: 'REJECT_MALFORMED_INPUT',
    source: `
(assert true)
(check-sat)
(assert undeclared_symbol)
`,
    expected: 'ERROR',
  },
];

let passed = 0;

for (const [tool, verify] of [
  ['z3', verifyWithZ3],
  ['cvc5', verifyWithCvc5],
] as const) {
  console.log(getExternalToolVersion(tool));

  for (const test of cases) {
    const result = verify(test.source);

    assert.equal(
      result.verdict,
      test.expected,
      JSON.stringify(result)
    );

    if (test.expected === 'ERROR') {
      assert.notEqual(result.verified, true);
    } else {
      assert.equal(result.verified, true);
    }

    passed++;
    console.log(`[PASS] ${tool}: ${test.name}`);
  }
}

console.log(`SMT EXECUTION INTEGRITY: ${passed}/8 PASS`);
