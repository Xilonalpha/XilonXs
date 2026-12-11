import { spawnSync } from 'child_process';
import path from 'path';
import fs from 'node:fs';
import os from 'node:os';
import {
  verifyDratCertificate,
  verifyLratCertificate,
  convertDratToLrat,
  generateConstructivePhpDrat,
} from '../src/core/dratLratEngine';
import {
  probeExternalVerifiers,
  verifyWithCppNative,
} from '../src/core/externalVerifiers';
import {
  createIncrementalSession,
  stepIncrementalSession,
  loadIncrementalSession,
} from '../src/core/incrementalProver';
import { generatePigeonholeCnf, generateTseitinCnf } from '../src/engine/combinatorialGenerators';
import { formatDimacs } from '../src/engine/cdclSolver';

function runPythonVerifier(payload: unknown): any {
  const proc = spawnSync('python3', [path.resolve(process.cwd(), 'scripts/independent_verifier.py')], {
    input: JSON.stringify(payload),
    encoding: 'utf-8',
  });
  if (proc.status !== 0) {
    throw new Error(`Python verifier failed: ${proc.stderr}`);
  }
  return JSON.parse(proc.stdout.trim());
}

console.log('=== 1. External Tool Probe ===');
const probe = probeExternalVerifiers();
console.log(probe);
const probeDir = fs.mkdtempSync(
  path.join(os.tmpdir(), 'xilon-probe-')
);

try {
  const cases = [
    {
      name: 'sat',
      cnf: 'p cnf 1 1\n1 0\n',
      code: 10,
      result: 'SATISFIABLE'
    },
    {
      name: 'unsat',
      cnf: 'p cnf 1 2\n1 0\n-1 0\n',
      code: 20,
      result: 'UNSATISFIABLE'
    }
  ];

  for (const c of cases) {
    const file = path.join(probeDir, c.name + '.cnf');
    fs.writeFileSync(file, c.cnf);

    const r = spawnSync('cadical', [file], {
      encoding: 'utf-8',
      timeout: 30000
    });

    const lines = (r.stdout || '').split(/\r?\n/);

    if (r.error || r.status !== c.code ||
        !lines.some(line => line.trim() === 's ' + c.result)) {
      throw new Error(
        'CaDiCaL probe failed: ' + c.name +
        ' exit=' + r.status + ' ' + r.stderr
      );
    }

    console.log('[PASS] CaDiCaL ' + c.result);
  }

  const leanFile = path.join(probeDir, 'Probe.lean');

  fs.writeFileSync(
    leanFile,
    'theorem xilonProbe : 2 + 2 = 4 := by decide\n' +
    '#print axioms xilonProbe\n'
  );

  const lean = spawnSync('lean', [leanFile], {
    encoding: 'utf-8',
    timeout: 60000
  });

  if (lean.error || lean.status !== 0 ||
      !lean.stdout.includes('xilonProbe') ||
      /sorryAx/.test(lean.stdout + lean.stderr)) {
    throw new Error(
      'Lean probe failed: ' + lean.stdout + lean.stderr
    );
  }

  console.log('[PASS] Lean real theorem compilation');

  fs.writeFileSync(
    leanFile,
    'theorem xilonInvalid : 1 = 2 := by decide\n'
  );

  const invalid = spawnSync('lean', [leanFile], {
    encoding: 'utf-8',
    timeout: 60000
  });

  if (invalid.error || invalid.status === null ||
      invalid.status === 0) {
    throw new Error('Lean negative probe failed');
  }

  console.log('[PASS] Lean rejects false theorem');
} finally {
  fs.rmSync(probeDir, { recursive: true, force: true });
}

console.log('\n=== 2. Constructive O(n^3) Extended-Resolution DRAT/LRAT for PHP_n^{n+1} ===');
for (let n = 2; n <= 7; n++) {
  const php = generatePigeonholeCnf(n);
  const dimacs = formatDimacs(php);
  const gen = generateConstructivePhpDrat(n);
  const tsDrat = verifyDratCertificate(php, gen.dratText);
  const cppDrat = verifyWithCppNative('drat', dimacs, gen.dratText);
  const pyDrat = runPythonVerifier({ kind: 'drat', dimacs, dratText: gen.dratText });
  const lratText = convertDratToLrat(php, gen.dratText);
  const tsLrat = verifyLratCertificate(php, lratText);
  const pyLrat = runPythonVerifier({ kind: 'lrat', dimacs, lratText });

  console.log(
    `PHP_${n}^${n + 1}: steps=${gen.totalSteps}, extVars=${gen.extensionVarsUsed}, TS_DRAT=${tsDrat.verified} (RUP=${tsDrat.rupSteps}, RAT=${tsDrat.ratSteps}), CPP=${cppDrat.verified}, PY_DRAT=${pyDrat.verified}, TS_LRAT=${tsLrat.verified}, PY_LRAT=${pyLrat.verified}`
  );
  if (!tsDrat.verified || !cppDrat.verified || !pyDrat.verified || !tsLrat.verified || !pyLrat.verified) {
    throw new Error(`Verification mismatch at PHP_${n}: tsDrat=${tsDrat.reason}, cpp=${cppDrat.details}, tsLrat=${tsLrat.reason}`);
  }
}

console.log('\n=== 3. Forgery / Negative RAT & LRAT Tests ===');
const php3 = generatePigeonholeCnf(3);
const badDrat = '1 0\n0\n';
const badDratTs = verifyDratCertificate(php3, badDrat);
const badDratCpp = verifyWithCppNative('drat', formatDimacs(php3), badDrat);
console.log('Bad DRAT [1 0] on PHP_3:', { ts: badDratTs.verified, cpp: badDratCpp.verified });
if (badDratTs.verified || badDratCpp.verified) throw new Error('Bad DRAT was accepted!');

const validPhp3 = generateConstructivePhpDrat(3);
const validLrat3 = convertDratToLrat(php3, validPhp3.dratText);
// Corrupt one hint in LRAT
const lratLines = validLrat3.trim().split('\n');
const corruptedLrat = lratLines
  .map((line, i) => (i === lratLines.length - 1 ? line.replace(/\d+ 0$/, '1 0') : line))
  .join('\n');
const badLratRes = verifyLratCertificate(php3, corruptedLrat);
console.log('Corrupted LRAT hint rejected:', !badLratRes.verified, badLratRes.reason);
if (badLratRes.verified) throw new Error('Corrupted LRAT was accepted!');

console.log('\n=== 4. Incremental Proof Tree Pause/Resume Check ===');
const tseitin = generateTseitinCnf(8, true, 'circulant').cnf;
const session = createIncrementalSession(tseitin, 'stage1_smoke_tseitin');
const step1 = stepIncrementalSession(tseitin, session, { maxNodesToProcess: 2, conflictBudgetPerNode: 5 });
console.log('After step 1:', {
  status: step1.status,
  openQueue: step1.openQueue.length,
  totalConflicts: step1.totalConflicts,
  nodesCount: Object.keys(step1.nodes).length,
});
let reloaded = loadIncrementalSession('stage1_smoke_tseitin');
let guard = 0;
while (reloaded.status === 'IN_PROGRESS' && guard++ < 50) {
  reloaded = stepIncrementalSession(tseitin, reloaded, { maxNodesToProcess: 3, conflictBudgetPerNode: 12 });
}
console.log('After resume completion:', {
  status: reloaded.status,
  totalConflicts: reloaded.totalConflicts,
  reusedCertifiedBranches: reloaded.reusedCertifiedBranches,
  globalSteps: reloaded.globalRupSteps.length,
});
if (reloaded.status !== 'UNSAT') throw new Error(`Expected UNSAT, got ${reloaded.status}`);

console.log('\nSTAGE 1 SMOKE CHECK PASSED.');
