import assert from 'node:assert/strict';
import fs from 'fs';
import os from 'os';
import path from 'path';

import {
  verifyLeanTheorem
} from '../src/core/leanExecutionIntegrity';

const dir = fs.mkdtempSync(
  path.join(os.tmpdir(), 'xilon_lean_test_')
);

const file = path.join(dir, 'Test.lean');

let passed = 0;

function test(
  name: string,
  source: string,
  ref: string,
  expected: boolean
) {
  fs.writeFileSync(file, source);

  const result = verifyLeanTheorem(file, ref);

  assert.equal(
    result.verified,
    expected,
    JSON.stringify(result)
  );

  passed++;
  console.log('PASS:', name);
}

try {
  test(
    'Valid theorem',
    'theorem valid : 2 + 2 = 4 := by rfl',
    'valid', true
  );

  test(
    'False theorem',
    'theorem fake : 1 = 2 := by rfl',
    'fake', false
  );

  test(
    'Sorry injection',
    'theorem fake : 1 = 2 := by sorry',
    'fake', false
  );

  test(
    'Custom axiom',
    'axiom forged : 1 = 2\n' +
    'theorem fake : 1 = 2 := forged',
    'fake', false
  );

  test(
    'Missing theorem',
    'theorem valid : True := by trivial',
    'missing', false
  );

  test(
    'Namespace mismatch',
    'namespace A\n' +
    'theorem valid : True := by trivial\n' +
    'end A',
    'B.valid', false
  );

  test(
    'Valid namespaced theorem',
    'namespace A\n' +
    'theorem valid : True := by trivial\n' +
    'end A',
    'A.valid', true
  );

  test(
    'Admit injection',
    'theorem fake : False := by admit',
    'fake', false
  );

  console.log(
    `LEAN EXECUTION INTEGRITY: ${passed}/8 PASSED`
  );

} finally {
  fs.rmSync(dir, {
    recursive: true,
    force: true,
  });
}
