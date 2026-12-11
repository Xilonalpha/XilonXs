import fs from 'fs';
import path from 'path';
import os from 'os';
import crypto from 'crypto';
import { spawnSync } from 'child_process';

export interface LeanExecutionEvidence {
  verified: boolean;
  theoremRef: string;
  sourceSha256: string;
  outputSha256: string;
  leanVersion: string;
  axioms: string[];
  exitCode: number | null;
  reason: string;
}

const allowedAxioms = new Set([
  'propext',
  'Classical.choice',
  'Quot.sound',
]);

function sha256(value: string): string {
  return crypto.createHash('sha256')
    .update(value)
    .digest('hex');
}

export function verifyLeanTheorem(
  sourcePath: string,
  theoremRef: string
): LeanExecutionEvidence {

  const result: LeanExecutionEvidence = {
    verified: false,
    theoremRef,
    sourceSha256: '',
    outputSha256: '',
    leanVersion: '',
    axioms: [],
    exitCode: null,
    reason: 'Verification not completed',
  };

  let tmpDir: string | undefined;

  try {
    if (!/^[A-Za-z_][A-Za-z0-9_'.]*$/.test(theoremRef)) {
      throw new Error('Invalid theorem reference');
    }

    const version = spawnSync(
      'lean', ['--version'],
      { encoding: 'utf8', timeout: 10000 }
    );

    if (version.error || version.status !== 0 ||
        !version.stdout?.trim()) {
      throw new Error('Lean unavailable');
    }

    result.leanVersion = version.stdout.trim();

    const source = fs.readFileSync(
      path.resolve(sourcePath), 'utf8'
    );

    result.sourceSha256 = sha256(source);

    tmpDir = fs.mkdtempSync(
      path.join(os.tmpdir(), 'xilon_lean_integrity_')
    );

    const file = path.join(tmpDir, 'Audit.lean');

    fs.writeFileSync(file,
      source +
      '\n\n#print axioms ' + theoremRef + '\n'
    );

    const proc = spawnSync('lean', [file], {
      encoding: 'utf8',
      timeout: 120000,
      maxBuffer: 16 * 1024 * 1024,
    });

    result.exitCode = proc.status;

    const stdout = proc.stdout || '';
    const stderr = proc.stderr || '';

    result.outputSha256 = sha256(
      stdout + '\n' + stderr
    );

    if (proc.error || proc.signal ||
        proc.status !== 0) {
      throw new Error(
        'Lean compilation failed: ' +
        (stderr || stdout).slice(-2000)
      );
    }

    const prefix = "'" + theoremRef + "'";

    const records = stdout.split(/\r?\n/)
      .filter(line =>
        line.startsWith(prefix + ' depends on axioms:') ||
        line.trim() ===
          prefix + ' does not depend on any axioms'
      );

    if (records.length !== 1) {
      throw new Error(
        'Missing or ambiguous axiom evidence'
      );
    }

    const record = records[0];

    if (record.includes('depends on axioms:')) {
      const match = record.match(/\[([^\]]*)\]/);

      if (!match) {
        throw new Error('Malformed axiom evidence');
      }

      result.axioms = match[1]
        .split(',')
        .map(x => x.trim())
        .filter(Boolean);
    }

    if (result.axioms.some(
      x => !allowedAxioms.has(x)
    )) {
      throw new Error('Nonstandard axiom detected');
    }

    result.verified = true;
    result.reason = 'Lean compilation and axiom audit passed';

  } catch (error) {
    result.reason = String(error);
  } finally {
    if (tmpDir) {
      fs.rmSync(tmpDir, {
        recursive: true,
        force: true,
      });
    }
  }

  return result;
}
