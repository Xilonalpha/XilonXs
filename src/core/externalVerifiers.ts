import crypto from 'crypto';
import fs from 'fs';
import os from 'os';
import path from 'path';
import { spawnSync } from 'child_process';
import { formatDimacs, verifySatModel, type DimacsCnf } from '../engine/cdclSolver';

function sha256Hex(text: string): string {
  return crypto.createHash('sha256').update(text, 'utf-8').digest('hex');
}

export interface ExternalToolsProbe {
  cppNativeVerifier: boolean;
  python3: boolean;
  cadical: boolean;
  kissat: boolean;
  z3: boolean;
  cvc5: boolean;
  dratTrim: boolean;
  lratCheck: boolean;
  lean4: boolean;
}

const CPP_SOURCE = path.resolve(process.cwd(), 'scripts', 'cpp_verifier.cpp');
const CPP_BINARY = path.resolve(process.cwd(), 'scripts', 'cpp_verifier');


function hasBinary(cmd: string): boolean {
  const dirs = (process.env.PATH || '').split(path.delimiter);
  for (const dir of dirs) {
    try {
      const file = path.join(dir, cmd);
      fs.accessSync(file, fs.constants.X_OK);
      if (fs.statSync(file).isFile()) return true;
    } catch {}
  }
  return false;
}

const versionCache = new Map<string, string>();

export function getExternalToolVersion(cmd: string): string {
  const cached = versionCache.get(cmd);
  if (cached) return cached;

  if (!hasBinary(cmd)) return 'NOT_INSTALLED';

  const proc = spawnSync(cmd, ['--version'], {
    encoding: 'utf-8',
    timeout: 5000,
  });

  if (proc.error || proc.status !== 0) return 'UNKNOWN';

  const output = `${proc.stdout || ''}\n${proc.stderr || ''}`.trim();
  const version = output.split(/\r?\n/).find(
    line => line.trim().length > 0
  )?.trim() || 'UNKNOWN';

  versionCache.set(cmd, version);
  return version;
}

function cppVerifierRunnable(binary: string): boolean {
  const proc = spawnSync(binary, [], {
    encoding: 'utf-8',
    timeout: 3000,
  });
  return !proc.error && proc.signal === null &&
    proc.status !== null;
}

export function ensureCppVerifierCompiled(): boolean {
  if (!fs.existsSync(CPP_SOURCE)) return false;

  if (fs.existsSync(CPP_BINARY)) {
    const srcStat = fs.statSync(CPP_SOURCE);
    const binStat = fs.statSync(CPP_BINARY);

    if (binStat.mtimeMs >= srcStat.mtimeMs &&
        cppVerifierRunnable(CPP_BINARY)) return true;
  }

  const compilers = [
    process.env.CXX,
    'clang++',
    'g++',
    'c++'
  ].filter((c): c is string => Boolean(c));

  const tempBinary = CPP_BINARY + '.' + process.pid + '.tmp';

  for (const compiler of compilers) {
    try {
      const res = spawnSync(compiler, [
        '-O2', '-std=c++17',
        CPP_SOURCE, '-o', tempBinary
      ], {
        encoding: 'utf-8',
        timeout: 120000,
      });

      if (res.status === 0 &&
          fs.existsSync(tempBinary) &&
          cppVerifierRunnable(tempBinary)) {
        fs.chmodSync(tempBinary, 0o755);
        fs.renameSync(tempBinary, CPP_BINARY);
        return true;
      }
    } finally {
      fs.rmSync(tempBinary, { force: true });
    }
  }

  return false;
}

export function probeExternalVerifiers(): ExternalToolsProbe {
  return {
    cppNativeVerifier: ensureCppVerifierCompiled(),
    python3: hasBinary('python3'),
    cadical: hasBinary('cadical'),
    kissat: hasBinary('kissat'),
    z3: hasBinary('z3'),
    cvc5: hasBinary('cvc5'),
    dratTrim: hasBinary('drat-trim'),
    lratCheck: hasBinary('lrat-check'),
    lean4: hasBinary('lean'),
  };
}

export interface ExternalCheckResult {
  tool: string;
  executed: boolean;
  verified: boolean | null;
  status: 'VERIFIED' | 'REJECTED' | 'NOT_INSTALLED_IN_SANDBOX' | 'EXECUTION_ERROR';
  verdict?: 'SAT' | 'UNSAT' | 'UNKNOWN' | 'ERROR';
  certificateSha256?: string;
  details: string;
}

export function verifyWithCppNative(
  mode: 'sat' | 'drat' | 'lrat',
  dimacsText: string,
  proofOrModelText: string
): ExternalCheckResult {
  if (!ensureCppVerifierCompiled()) {
    return {
      tool: 'cpp_verifier (C++17)',
      executed: false,
      verified: null,
      status: 'NOT_INSTALLED_IN_SANDBOX',
      details: 'g++ indisponibil pentru compilarea verificatorului C++.',
    };
  }
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'xilonai_cpp_'));
  try {
    const cnfPath = path.join(tmpDir, 'input.cnf');
    const proofPath = path.join(
      tmpDir,
      mode === 'sat' ? 'model.txt' : mode === 'lrat' ? 'proof.lrat' : 'proof.drat'
    );
    fs.writeFileSync(cnfPath, dimacsText, 'utf-8');
    fs.writeFileSync(proofPath, proofOrModelText, 'utf-8');
    const proc = spawnSync(CPP_BINARY, [mode, cnfPath, proofPath], {
      encoding: 'utf-8',
      timeout: 12000,
    });
    if (proc.status !== 0 || !proc.stdout.trim()) {
      return {
        tool: 'cpp_verifier (C++17)',
        executed: false,
        verified: null,
        status: 'EXECUTION_ERROR',
        details: proc.stderr?.trim() || 'Eroare rulare cpp_verifier.',
      };
    }
    const parsed = JSON.parse(proc.stdout.trim());
    return {
      tool: 'cpp_verifier (C++17)',
      executed: true,
      verified: Boolean(parsed.verified),
      status: parsed.verified ? 'VERIFIED' : 'REJECTED',
      verdict: parsed.verified ? (mode === 'sat' ? 'SAT' : 'UNSAT') : 'ERROR',
      certificateSha256: sha256Hex(proofOrModelText),
      details: parsed.reason,
    };
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

export function verifyWithDratTrim(dimacsText: string, dratText: string): ExternalCheckResult {
  if (!hasBinary('drat-trim')) {
    return {
      tool: 'drat-trim',
      executed: false,
      verified: null,
      status: 'NOT_INSTALLED_IN_SANDBOX',
      details: 'drat-trim nu este instalat.',
    };
  }
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'xilonai_drattrim_'));
  try {
    fs.writeFileSync(path.join(tmpDir, 'in.cnf'), dimacsText, 'utf-8');
    fs.writeFileSync(path.join(tmpDir, 'proof.drat'), dratText, 'utf-8');
    const proc = spawnSync('drat-trim', ['in.cnf', 'proof.drat'], {
      cwd: tmpDir,
      encoding: 'utf-8',
      timeout: 15000,
    });
    const out = `${proc.stdout || ''}\n${proc.stderr || ''}`;
    const ok = proc.status === 0 && out.includes('s VERIFIED');
    return {
      tool: 'drat-trim (Marijn Heule)',
      executed: true,
      verified: ok,
      status: ok ? 'VERIFIED' : 'REJECTED',
      verdict: ok ? 'UNSAT' : 'ERROR',
      certificateSha256: sha256Hex(dratText),
      details: out.trim().split('\n').slice(-4).join(' | '),
    };
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

export function verifyWithLratCheck(dimacsText: string, lratText: string): ExternalCheckResult {
  if (!hasBinary('lrat-check')) {
    return {
      tool: 'lrat-check',
      executed: false,
      verified: null,
      status: 'NOT_INSTALLED_IN_SANDBOX',
      details: 'lrat-check nu este instalat.',
    };
  }
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'xilonai_lratcheck_'));
  try {
    fs.writeFileSync(path.join(tmpDir, 'in.cnf'), dimacsText, 'utf-8');
    fs.writeFileSync(path.join(tmpDir, 'proof.lrat'), lratText, 'utf-8');
    const proc = spawnSync('lrat-check', ['in.cnf', 'proof.lrat'], {
      cwd: tmpDir,
      encoding: 'utf-8',
      timeout: 15000,
    });
    const out = `${proc.stdout || ''}\n${proc.stderr || ''}`;
    const ok = proc.status === 0 && (out.includes('s VERIFIED') || out.includes('c VERIFIED'));
    return {
      tool: 'lrat-check',
      executed: true,
      verified: ok,
      status: ok ? 'VERIFIED' : 'REJECTED',
      verdict: ok ? 'UNSAT' : 'ERROR',
      certificateSha256: sha256Hex(lratText),
      details: out.trim().split('\n').slice(-4).join(' | '),
    };
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

export function verifyWithLean4(leanSource: string): ExternalCheckResult {
  if (!hasBinary('lean')) {
    return {
      tool: 'lean',
      executed: false,
      verified: null,
      status: 'NOT_INSTALLED_IN_SANDBOX',
      details: 'Lean 4 nu este instalat.',
    };
  }
  const codeWithoutComments = leanSource
    .replace(/\/-[\s\S]*?-\//g, ' ')
    .replace(/--.*$/gm, ' ');
  if (/\b(sorry|admit|axiom)\b/.test(codeWithoutComments)) {
    return {
      tool: getExternalToolVersion('lean'),
      executed: false,
      verified: false,
      status: 'REJECTED',
      details: 'Fișierul Lean 4 conține cuvinte cheie nepermise (sorry / admit / axiom).',
    };
  }
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'xilonai_lean_'));
  try {
    const file = path.join(tmpDir, 'Check.lean');
    fs.writeFileSync(file, leanSource, 'utf-8');
    const proc = spawnSync('lean', [file], {
      cwd: tmpDir,
      encoding: 'utf-8',
      timeout: 20000,
    });
    const ok = proc.status === 0;
    return {
      tool: getExternalToolVersion('lean'),
      executed: true,
      verified: ok,
      status: ok ? 'VERIFIED' : 'REJECTED',
      details: ok
        ? 'Compilare Lean reușită; filtrul lexical a fost trecut.'
        : (proc.stderr || proc.stdout || 'Eroare compilare Lean 4').trim(),
    };
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

export function verifyCoreLeanRulesModule(): ExternalCheckResult & {
  theoremNames: string[];
  filePath: string;
} {
  const rulesPath = path.resolve(process.cwd(), 'lean', 'XilonaiEngineRules.lean');
  if (!fs.existsSync(rulesPath)) {
    return {
      tool: getExternalToolVersion('lean'),
      executed: false,
      verified: false,
      status: 'EXECUTION_ERROR',
      details: 'Fișierul lean/XilonaiEngineRules.lean nu există.',
      theoremNames: [],
      filePath: rulesPath,
    };
  }
  const src = fs.readFileSync(rulesPath, 'utf-8');
  const theoremNames = Array.from(src.matchAll(/theorem\s+([A-Za-z0-9_']+)/g)).map((m) => m[1]);
  const res = verifyWithLean4(src);
  return {
    ...res,
    theoremNames,
    filePath: rulesPath,
  };
}


/**
 * Two-phase execution for generated SMT-LIB scripts
 * with a single check-sat and optional final get-model.
 * Other scripts retain strict original execution.
 */
function runSmtTwoPhase(
  tool: 'z3' | 'cvc5',
  args: string[],
  file: string,
  source: string,
  cwd: string
) {
  const run = () => spawnSync(tool, args, {
    cwd,
    encoding: 'utf-8',
    timeout: 15000,
    maxBuffer: 16 * 1024 * 1024,
  });

  // Restrict transformation to the generated script format.
  const finalModel = /\(get-model\)\s*$/;
  const checks = source.match(/\(check-sat\)/g) || [];
  const models = source.match(/\(get-model\)/g) || [];

  if (
    checks.length !== 1 ||
    models.length !== 1 ||
    !finalModel.test(source) ||
    !/\(check-sat\)\s*\(get-model\)\s*$/.test(source)
  ) {
    return run();
  }

  const decisionSource = source.replace(finalModel, '');

  fs.writeFileSync(file, decisionSource, 'utf-8');

  try {
    const decision = run();

    if (
      decision.error ||
      decision.signal ||
      decision.status !== 0
    ) {
      return decision;
    }

    const verdict = (decision.stdout || '')
      .trim().split(/\r?\n/)[0]?.trim();

    if (verdict !== 'sat') {
      return decision;
    }

    fs.writeFileSync(file, source, 'utf-8');

    return run();

  } finally {
    fs.writeFileSync(file, source, 'utf-8');
  }
}

export function verifyWithZ3(smt2Text: string, cnfForModelCheck?: DimacsCnf): ExternalCheckResult {
  if (!hasBinary('z3')) {
    return {
      tool: 'z3',
      executed: false,
      verified: null,
      status: 'NOT_INSTALLED_IN_SANDBOX',
      details: 'Z3 nu este instalat.',
    };
  }
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'xilonai_z3_'));
  try {
    const file = path.join(tmpDir, 'input.smt2');
    fs.writeFileSync(file, smt2Text, 'utf-8');
    const proc = runSmtTwoPhase(
      'z3', ['-smt2', file],
      file, smt2Text, tmpDir
    );
    if (proc.error || proc.signal || proc.status !== 0) {
      return {
        tool: getExternalToolVersion('z3'),
        executed: proc.pid > 0,
        verified: null,
        status: 'EXECUTION_ERROR',
        verdict: 'ERROR',
        details: proc.error?.message ||
          proc.stderr || 'Proces SMT incomplet sau esuat.',
      };
    }

    const out = (proc.stdout || '').trim();
    const lines = out.split(/\r?\n/);
    const first = lines[0]?.trim();
    if (first === 'unsat') {
      return {
        tool: getExternalToolVersion('z3'),
        executed: true,
        verified: true,
        status: 'VERIFIED',
        verdict: 'UNSAT',
        certificateSha256: sha256Hex(smt2Text),
        details: 'Z3 returnat: unsat.',
      };
    }
    if (first === 'unknown') {
      return {
        tool: getExternalToolVersion('z3'),
        executed: true,
        verified: null,
        status: 'REJECTED',
        verdict: 'UNKNOWN',
        certificateSha256: sha256Hex(smt2Text),
        details: 'Z3 returnat: unknown.',
      };
    }
    if (first === 'sat') {
      if (cnfForModelCheck) {
        const assign = new Map<number, boolean>();
        const re = /\(define-fun\s+x_(\d+)\s+\(\)\s+Bool\s+(true|false)\)/g;
        let m: RegExpExecArray | null;
        while ((m = re.exec(out)) !== null) {
          assign.set(Number(m[1]), m[2] === 'true');
        }
        const model: number[] = [];
        for (let v = 1; v <= cnfForModelCheck.numVars; v++) {
          const val = assign.get(v) ?? false;
          model.push(val ? v : -v);
        }
        const check = verifySatModel(cnfForModelCheck, model);
        return {
          tool: getExternalToolVersion('z3'),
          executed: true,
          verified: check.valid,
          status: check.valid ? 'VERIFIED' : 'REJECTED',
          verdict: check.valid ? 'SAT' : 'ERROR',
          certificateSha256: sha256Hex(out),
          details: `Z3 sat -> verificare independentă model: ${check.reason}`,
        };
      }
      return {
        tool: getExternalToolVersion('z3'),
        executed: true,
        verified: true,
        status: 'VERIFIED',
        verdict: 'SAT',
        certificateSha256: sha256Hex(out),
        details: 'Z3 returnat: sat.',
      };
    }
    return {
      tool: getExternalToolVersion('z3'),
      executed: true,
      verified: false,
      status: 'EXECUTION_ERROR',
      verdict: 'ERROR',
      details: out.slice(0, 300) || proc.stderr || 'Ieșire necunoscută Z3.',
    };
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

export function verifyWithCvc5(smt2Text: string, cnfForModelCheck?: DimacsCnf): ExternalCheckResult {
  if (!hasBinary('cvc5')) {
    return {
      tool: 'cvc5',
      executed: false,
      verified: null,
      status: 'NOT_INSTALLED_IN_SANDBOX',
      details: 'cvc5 nu este instalat.',
    };
  }
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'xilonai_cvc5_'));
  try {
    const file = path.join(tmpDir, 'input.smt2');
    fs.writeFileSync(file, smt2Text, 'utf-8');
    const proc = runSmtTwoPhase(
      'cvc5', ['--lang', 'smt2', '--produce-models', '--check-proofs', file],
      file, smt2Text, tmpDir
    );
    if (proc.error || proc.signal || proc.status !== 0) {
      return {
        tool: getExternalToolVersion('cvc5'),
        executed: proc.pid > 0,
        verified: null,
        status: 'EXECUTION_ERROR',
        verdict: 'ERROR',
        details: proc.error?.message ||
          proc.stderr || 'Proces SMT incomplet sau esuat.',
      };
    }

    const out = (proc.stdout || '').trim();
    const lines = out.split(/\r?\n/);
    const first = lines[0]?.trim();
    if (first === 'unsat') {
      return {
        tool: getExternalToolVersion('cvc5'),
        executed: true,
        verified: true,
        status: 'VERIFIED',
        verdict: 'UNSAT',
        certificateSha256: sha256Hex(smt2Text),
        details: 'cvc5 returnat: unsat (cu --check-proofs verificat intern).',
      };
    }
    if (first === 'unknown') {
      return {
        tool: getExternalToolVersion('cvc5'),
        executed: true,
        verified: null,
        status: 'REJECTED',
        verdict: 'UNKNOWN',
        certificateSha256: sha256Hex(smt2Text),
        details: 'cvc5 returnat: unknown.',
      };
    }
    if (first === 'sat') {
      if (cnfForModelCheck) {
        const assign = new Map<number, boolean>();
        const re = /\(define-fun\s+x_(\d+)\s+\(\)\s+Bool\s+(true|false)\)/g;
        let m: RegExpExecArray | null;
        while ((m = re.exec(out)) !== null) {
          assign.set(Number(m[1]), m[2] === 'true');
        }
        const model: number[] = [];
        for (let v = 1; v <= cnfForModelCheck.numVars; v++) {
          const val = assign.get(v) ?? false;
          model.push(val ? v : -v);
        }
        const check = verifySatModel(cnfForModelCheck, model);
        return {
          tool: getExternalToolVersion('cvc5'),
          executed: true,
          verified: check.valid,
          status: check.valid ? 'VERIFIED' : 'REJECTED',
          verdict: check.valid ? 'SAT' : 'ERROR',
          certificateSha256: sha256Hex(out),
          details: `cvc5 sat -> verificare independentă model: ${check.reason}`,
        };
      }
      return {
        tool: getExternalToolVersion('cvc5'),
        executed: true,
        verified: true,
        status: 'VERIFIED',
        verdict: 'SAT',
        certificateSha256: sha256Hex(out),
        details: 'cvc5 returnat: sat.',
      };
    }
    return {
      tool: getExternalToolVersion('cvc5'),
      executed: true,
      verified: false,
      status: 'EXECUTION_ERROR',
      verdict: 'ERROR',
      details: out.slice(0, 300) || proc.stderr || 'Ieșire necunoscută cvc5.',
    };
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

export interface ExternalSatRunResult {
  solver: 'cadical' | 'kissat';
  solverStatus: 'SAT' | 'UNSAT' | 'ERROR';
  mathematicallyVerified: boolean;
  model: number[] | null;
  dratText: string | null;
  dratTrimCheck: ExternalCheckResult | null;
  cppCheck: ExternalCheckResult | null;
  details: string;
}

/**
 * Executes real CaDiCaL or Kissat on a CNF, parses either the SAT model or DRAT proof,
 * and INDEPENDENTLY verifies the mathematical truth (never relying on exit codes alone!).
 */
export function solveAndVerifyExternalSat(
  solver: 'cadical' | 'kissat',
  cnf: DimacsCnf
): ExternalSatRunResult {
  if (!hasBinary(solver)) {
    return {
      solver,
      solverStatus: 'ERROR',
      mathematicallyVerified: false,
      model: null,
      dratText: null,
      dratTrimCheck: null,
      cppCheck: null,
      details: `${solver} nu este instalat.`,
    };
  }
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), `xilonai_${solver}_`));
  try {
    const dimacs = formatDimacs(cnf);
    const cnfPath = path.join(tmpDir, 'problem.cnf');
    const proofPath = path.join(tmpDir, 'proof.drat');
    fs.writeFileSync(cnfPath, dimacs, 'utf-8');

    const args =
      solver === 'cadical'
        ? ['--no-binary', cnfPath, proofPath]
        : ['--no-binary', cnfPath, proofPath];

    const proc = spawnSync(solver, args, {
      cwd: tmpDir,
      encoding: 'utf-8',
      timeout: 20000,
    });
    const out = proc.stdout || '';

    if (out.includes('s SATISFIABLE')) {
      const lits: number[] = [];
      for (const line of out.split(/\r?\n/)) {
        const trimmed = line.trim();
        if (trimmed.startsWith('v ')) {
          for (const tok of trimmed.slice(2).trim().split(/\s+/)) {
            const n = Number(tok);
            if (n !== 0 && Number.isSafeInteger(n)) lits.push(n);
          }
        }
      }
      // Complete any unassigned don't-care vars deterministically if solver omitted tautological vars
      const present = new Set(lits.map((l) => Math.abs(l)));
      for (let v = 1; v <= cnf.numVars; v++) {
        if (!present.has(v)) lits.push(v);
      }
      const tsCheck = verifySatModel(cnf, lits);
      const cppCheck = verifyWithCppNative('sat', dimacs, lits.join(' '));
      return {
        solver,
        solverStatus: 'SAT',
        mathematicallyVerified: tsCheck.valid && Boolean(cppCheck.verified),
        model: lits,
        dratText: null,
        dratTrimCheck: null,
        cppCheck,
        details: `${solver} SAT verificat independent: TS=${tsCheck.valid}, C++=${cppCheck.verified}`,
      };
    }

    if (out.includes('s UNSATISFIABLE') && fs.existsSync(proofPath)) {
      const dratText = fs.readFileSync(proofPath, 'utf-8');
      const dratTrimCheck = verifyWithDratTrim(dimacs, dratText);
      const cppCheck = verifyWithCppNative('drat', dimacs, dratText);
      return {
        solver,
        solverStatus: 'UNSAT',
        mathematicallyVerified: Boolean(dratTrimCheck.verified) && Boolean(cppCheck.verified),
        model: null,
        dratText,
        dratTrimCheck,
        cppCheck,
        details: `${solver} UNSAT verificat independent: drat-trim=${dratTrimCheck.verified}, C++=${cppCheck.verified}`,
      };
    }

    return {
      solver,
      solverStatus: 'ERROR',
      mathematicallyVerified: false,
      model: null,
      dratText: null,
      dratTrimCheck: null,
      cppCheck: null,
      details: `${solver} nu a produs martor SAT sau certificat DRAT verificabil.`,
    };
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

export function runExternalBinaryAdapter(
  tool: 'cadical' | 'kissat' | 'z3' | 'cvc5' | 'drat-trim' | 'lrat-check' | 'lean',
  args: string[],
  inputFiles: Record<string, string>
): ExternalCheckResult {
  if (!hasBinary(tool)) {
    return {
      tool,
      executed: false,
      verified: null,
      status: 'NOT_INSTALLED_IN_SANDBOX',
      details: `Binarul extern "${tool}" nu este instalat în acest container Linux.`,
    };
  }
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), `xilonai_${tool}_`));
  try {
    for (const [name, content] of Object.entries(inputFiles)) {
      fs.writeFileSync(path.join(tmpDir, name), content, 'utf-8');
    }
    const proc = spawnSync(tool, args, {
      cwd: tmpDir,
      encoding: 'utf-8',
      timeout: 15000,
    });
    if (tool === 'lean') {
      const ok = proc.status === 0;
      return {
        tool: getExternalToolVersion('lean'),
        executed: true,
        verified: ok,
        status: ok ? 'VERIFIED' : 'REJECTED',
        details: ok
          ? 'Compilare Lean 4 reușită fără erori.'
          : proc.stderr || proc.stdout || 'Eroare compilare Lean 4.',
      };
    }
    if (tool === 'drat-trim' || tool === 'lrat-check') {
      const out = (proc.stdout || '') + (proc.stderr || '');
      const ok = proc.status === 0 && (out.includes('s VERIFIED') || out.includes('c VERIFIED'));
      return {
        tool,
        executed: true,
        verified: ok,
        status: ok ? 'VERIFIED' : 'REJECTED',
        details: out.trim(),
      };
    }
    return {
      tool,
      executed: true,
      verified: null,
      status: 'EXECUTION_ERROR',
      details: (proc.stdout || proc.stderr || '').trim().slice(0, 500),
    };
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}
