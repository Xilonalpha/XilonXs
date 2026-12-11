/**
 * XILONAI — Minimal Trusted Computing Base (TCB) Kernel Checker (v2.0).
 * Standalone, zero-heuristic auditable verifier for:
 * 1) Parametric symbolic addition-chain proofs & unbounded BigInt AST specializations
 * 2) Incremental proof trees (DAG acyclicity, binary split coverage, full mathematical leaf & global RUP soundness, SAT witness verification)
 * 3) Addition chain witnesses & Kummer binary carry conservation
 */

import crypto from 'crypto';
import fs from 'fs';
import path from 'path';
import type { DimacsCnf } from '../engine/cdclSolver';
import type { IncrementalProofTree, SymbolicExpressionNode } from './types';
import type { ParametricProofCertificate } from './symbolicParametricProver';

export type TcbStatus = 'VALID' | 'INVALID' | 'UNKNOWN';

export interface TcbVerificationResult {
  checker: 'XILONAI-MINIMAL-TCB/2.0';
  status: TcbStatus;
  valid: boolean;
  verified: boolean;
  checksPerformed: number;
  passedChecks: string[];
  failedChecks: string[];
  details: string;
}

const CANONICAL_BIGINT_REGEX = /^(?:0|-?[1-9][0-9]*)$/;

/**
 * Strictly parses a canonical decimal integer string into BigInt without ever throwing unhandled exceptions.
 * Rejects non-strings, whitespace, empty strings, "-0", leading zeros ("00"), decimals ("1.5"), and suffixes ("12n").
 */
export function parseStrictBigInt(input: unknown): { ok: true; value: bigint } | { ok: false; error: string } {
  if (typeof input !== 'string') {
    return { ok: false, error: `Intrare non-string pentru BigInt: ${typeof input}` };
  }
  if (!CANONICAL_BIGINT_REGEX.test(input)) {
    return { ok: false, error: `Format BigInt necanonic sau invalid: "${input}"` };
  }
  try {
    return { ok: true, value: BigInt(input) };
  } catch (err) {
    return { ok: false, error: `Eroare la conversia BigInt: ${err instanceof Error ? err.message : String(err)}` };
  }
}

/**
 * Strictly parses a single RUP/DIMACS clause line.
 * Rejects blank lines (""), missing trailing 0, interior 0, "-0", "00", non-integers, or variables exceeding maxVar.
 */
export function parseStrictRupLine(
  line: unknown,
  maxVar: number
): { ok: true; lits: number[] } | { ok: false; error: string } {
  if (typeof line !== 'string') {
    return { ok: false, error: 'Linia RUP nu este string.' };
  }
  const trimmed = line.trim();
  if (trimmed.length === 0) {
    return { ok: false, error: 'Linie RUP vidă interzisă (nu poate fi interpretată drept clauza vidă ⊥).' };
  }
  const tokens = trimmed.split(/\s+/);
  const lits: number[] = [];
  for (let i = 0; i < tokens.length; i++) {
    const tok = tokens[i];
    if (!CANONICAL_BIGINT_REGEX.test(tok)) {
      return { ok: false, error: `Token RUP necanonic "${tok}" la poziția ${i}.` };
    }
    const num = Number(tok);
    if (!Number.isSafeInteger(num)) {
      return { ok: false, error: `Literalul "${tok}" depășește Number.MAX_SAFE_INTEGER.` };
    }
    if (i === tokens.length - 1) {
      if (num !== 0) {
        return { ok: false, error: `Linia RUP nu se termină cu terminatorul 0: "${trimmed}".` };
      }
    } else {
      if (num === 0) {
        return { ok: false, error: `Terminatorul 0 apare prematur la tokenul ${i} în "${trimmed}".` };
      }
      if (Math.abs(num) > maxVar) {
        return { ok: false, error: `Literalul ${num} depășește numărul de variabile (${maxVar}).` };
      }
      lits.push(num);
    }
  }
  return { ok: true, lits };
}

export function hammingBigTcb(n: bigint): number {
  if (n < 0n) return 0;
  let x = n;
  let w = 0;
  while (x > 0n) {
    if ((x & 1n) === 1n) w++;
    x >>= 1n;
  }
  return w;
}

export function carriesBigTcb(x: bigint, y: bigint): number {
  if (x < 0n || y < 0n) return 0;
  let a = x;
  let b = y;
  let carry = 0n;
  let total = 0;
  while (a > 0n || b > 0n || carry > 0n) {
    const ba = a & 1n;
    const bb = b & 1n;
    const nc = (ba & bb) | (carry & (ba ^ bb));
    if (nc === 1n) total++;
    carry = nc;
    a >>= 1n;
    b >>= 1n;
  }
  return total;
}

/**
 * Evaluates a SymbolicExpressionNode AST in exact BigInt arithmetic given variable bindings.
 */
export function evaluateSymbolicAstBigInt(
  node: SymbolicExpressionNode,
  env: Record<string, bigint>
): { ok: true; value: bigint } | { ok: false; error: string } {
  if (!node || typeof node !== 'object' || typeof node.op !== 'string') {
    return { ok: false, error: 'Nod AST invalid.' };
  }
  switch (node.op) {
    case 'CONST': {
      const parsed = parseStrictBigInt(node.value);
      if (parsed.ok === false) return parsed;
      return { ok: true, value: parsed.value };
    }
    case 'VAR': {
      if (!(node.name in env)) {
        return { ok: false, error: `Variabilă simbolică nelegată în AST: ${node.name}` };
      }
      return { ok: true, value: env[node.name] };
    }
    case 'ADD': {
      if (!Array.isArray(node.args) || node.args.length === 0) {
        return { ok: false, error: 'ADD fără argumente.' };
      }
      let acc = 0n;
      for (const arg of node.args) {
        const r = evaluateSymbolicAstBigInt(arg, env);
        if (!r.ok) return r;
        acc += r.value;
      }
      return { ok: true, value: acc };
    }
    case 'MUL': {
      if (!Array.isArray(node.args) || node.args.length === 0) {
        return { ok: false, error: 'MUL fără argumente.' };
      }
      let acc = 1n;
      for (const arg of node.args) {
        const r = evaluateSymbolicAstBigInt(arg, env);
        if (!r.ok) return r;
        acc *= r.value;
      }
      return { ok: true, value: acc };
    }
    case 'SUB': {
      if (!Array.isArray(node.args) || node.args.length !== 2) {
        return { ok: false, error: 'SUB necesită exact 2 argumente.' };
      }
      const l = evaluateSymbolicAstBigInt(node.args[0], env);
      if (!l.ok) return l;
      const r = evaluateSymbolicAstBigInt(node.args[1], env);
      if (!r.ok) return r;
      return { ok: true, value: l.value - r.value };
    }
    case 'POW': {
      if (!Array.isArray(node.args) || node.args.length !== 2) {
        return { ok: false, error: 'POW necesită exact 2 argumente.' };
      }
      const base = evaluateSymbolicAstBigInt(node.args[0], env);
      if (!base.ok) return base;
      const exp = evaluateSymbolicAstBigInt(node.args[1], env);
      if (!exp.ok) return exp;
      if (exp.value < 0n || exp.value > 4096n) {
        return { ok: false, error: `Exponent POW în afara domeniului TCB: ${exp.value}` };
      }
      return { ok: true, value: base.value ** exp.value };
    }
    case 'HAMMING':
    case 'HAMMING_WEIGHT': {
      const arg = evaluateSymbolicAstBigInt(node.arg, env);
      if (!arg.ok) return arg;
      if (arg.value < 0n) return { ok: false, error: 'Ponderea Hamming pe număr negativ.' };
      return { ok: true, value: BigInt(hammingBigTcb(arg.value)) };
    }
    case 'CARRIES': {
      const l = evaluateSymbolicAstBigInt(node.left, env);
      if (!l.ok) return l;
      const r = evaluateSymbolicAstBigInt(node.right, env);
      if (!r.ok) return r;
      if (l.value < 0n || r.value < 0n) return { ok: false, error: 'CARRIES pe număr negativ.' };
      return { ok: true, value: BigInt(carriesBigTcb(l.value, r.value)) };
    }
    default:
      return { ok: false, error: `Operator AST neacceptat în evaluarea exactă TCB: ${(node as { op: string }).op}` };
  }
}

function verifyLeanRuleExistsOnDisk(ruleName: string): boolean {
  try {
    const cleanName = ruleName.replace(/^XilonaiRules\./, '').trim();
    if (!/^[A-Za-z0-9_']+$/.test(cleanName)) return false;
    const rulesPath = path.resolve(process.cwd(), 'lean', 'XilonaiEngineRules.lean');
    if (!fs.existsSync(rulesPath)) return false;
    const rawContent = fs.readFileSync(rulesPath, 'utf-8');
    const codeOnly = rawContent
      .replace(/\/-[\s\S]*?-\//g, '')
      .replace(/--.*$/gm, '');
    if (/\bsorry\b/.test(codeOnly) || /\baxiom\b/.test(codeOnly)) return false;
    const declRegex = new RegExp(`\\b(?:theorem|lemma)\\s+${cleanName}\\b`);
    return declRegex.test(codeOnly);
  } catch {
    return false;
  }
}

export function computeParametricCertificateSha256(cert: {
  id: string;
  familyName: string;
  parameters: string[];
  parameterConstraints: string;
  symbolicStatement: string;
  closedFormBound: string;
  steps: unknown[];
  lean4UniversalRuleRefs: string[];
}): string {
  const payload = JSON.stringify({
    id: cert.id,
    familyName: cert.familyName,
    parameters: cert.parameters,
    parameterConstraints: cert.parameterConstraints,
    symbolicStatement: cert.symbolicStatement,
    closedFormBound: cert.closedFormBound,
    steps: cert.steps,
    lean4UniversalRuleRefs: cert.lean4UniversalRuleRefs,
  });
  return crypto.createHash('sha256').update(payload, 'utf-8').digest('hex');
}

/**
 * Minimal TCB Verifier for arbitrary-precision addition chain string sequences.
 * Never throws unhandled exceptions on malformed inputs.
 */
export function trustedVerifyAdditionChainBigInt(chainInput: unknown): TcbVerificationResult {
  const passed: string[] = [];
  const failed: string[] = [];
  let checks = 0;

  if (!Array.isArray(chainInput) || chainInput.length === 0) {
    return {
      checker: 'XILONAI-MINIMAL-TCB/2.0',
      status: 'INVALID',
      valid: false,
      verified: false,
      checksPerformed: 1,
      passedChecks: [],
      failedChecks: ['Lanț vid sau format non-array.'],
      details: 'Lanț invalid.',
    };
  }

  const vals: bigint[] = [];
  for (let i = 0; i < chainInput.length; i++) {
    checks++;
    const parsed = parseStrictBigInt(chainInput[i]);
    if (parsed.ok === false) {
      failed.push(`Element invalid la indexul ${i}: ${parsed.error}`);
    } else {
      vals.push(parsed.value);
    }
  }

  if (failed.length > 0) {
    return {
      checker: 'XILONAI-MINIMAL-TCB/2.0',
      status: 'INVALID',
      valid: false,
      verified: false,
      checksPerformed: checks,
      passedChecks: passed,
      failedChecks: failed,
      details: failed.join(' | '),
    };
  }

  checks++;
  if (vals[0] !== 1n) {
    failed.push(`Primul element este ${vals[0]}, așteptat 1.`);
  } else {
    passed.push('a_0 = 1 verificat.');
  }

  for (let idx = 1; idx < vals.length; idx++) {
    checks++;
    if (vals[idx] <= vals[idx - 1]) {
      failed.push(`Elementul ${idx} (${vals[idx]}) nu este strict crescător față de ${vals[idx - 1]}.`);
      continue;
    }
    let found = false;
    for (let i = idx - 1; i >= 0 && !found; i--) {
      for (let j = i; j >= 0; j--) {
        if (vals[i] + vals[j] === vals[idx]) {
          const k = carriesBigTcb(vals[i], vals[j]);
          if (hammingBigTcb(vals[idx]) !== hammingBigTcb(vals[i]) + hammingBigTcb(vals[j]) - k) {
            failed.push(`Conservarea Kummer a eșuat la pasul ${idx}.`);
          }
          found = true;
          break;
        }
      }
    }
    if (!found) {
      failed.push(`Elementul ${idx} (${vals[idx]}) nu este suma niciunei perechi anterioare.`);
    } else {
      passed.push(`Pasul ${idx} (${vals[idx]}) și identitatea Kummer verificate.`);
    }
  }

  const isOk = failed.length === 0;
  return {
    checker: 'XILONAI-MINIMAL-TCB/2.0',
    status: isOk ? 'VALID' : 'INVALID',
    valid: isOk,
    verified: isOk,
    checksPerformed: checks,
    passedChecks: passed,
    failedChecks: failed,
    details: isOk
      ? `TCB v2.0 a verificat independent ${vals.length - 1} pași BigInt și conservarea Kummer.`
      : failed.join(' | '),
  };
}

const CANONICAL_PARAMETRIC_FAMILIES: Record<
  string,
  {
    familyName: string;
    parameters: string[];
    symbolicStatement: string;
    closedFormBound: string;
    requiredRules: string[];
  }
> = {
  PARAM_PROOF_MERSENNE_BRAUER_UNBOUNDED: {
    familyName: 'Brauer Lifting (2^k - 1)',
    parameters: ['k'],
    symbolicStatement: '∀ k ≥ 2, ∀ lanț stea pentru k de lungime r, ℓ(2^k - 1) ≤ (k - 1) + r',
    closedFormBound: '(k - 1) + ℓ*(k)',
    requiredRules: [
      'brauer_block_lifting_rule',
      'carryCount_self',
      'hamming_add_of_zero_carries',
      'hamming_mersenne',
    ],
  },
  PARAM_PROOF_SPARSE_3POW_UNBOUNDED: {
    familyName: 'Sparse Ternary Power Sum (2^a + 2^b + 2^c)',
    parameters: ['a', 'b', 'c'],
    symbolicStatement: '∀ a > b > c ≥ 0, H(2^a + 2^b + 2^c) = 3 ∧ ℓ(2^a + 2^b + 2^c) ≤ a + 2',
    closedFormBound: 'a + 2',
    requiredRules: ['hamming_mul_pow2', 'hamming_add_of_zero_carries', 'kummer_binary_carry_conservation'],
  },
};

/**
 * Minimal TCB Verifier for Parametric Symbolic Proofs (v2.0).
 * Rejects forged claims (such as 1=2), tampered bounds/hashes, unverified Lean rules, and AST mismatches.
 */
export function trustedVerifyParametricProof(certInput: unknown): TcbVerificationResult {
  const passed: string[] = [];
  const failed: string[] = [];
  let checks = 0;

  if (!certInput || typeof certInput !== 'object') {
    return {
      checker: 'XILONAI-MINIMAL-TCB/2.0',
      status: 'INVALID',
      valid: false,
      verified: false,
      checksPerformed: 1,
      passedChecks: [],
      failedChecks: ['Certificatul parametric este nul sau nu este un obiect.'],
      details: 'Certificat invalid.',
    };
  }

  const cert = certInput as Partial<ParametricProofCertificate>;
  checks++;
  const canonicalSpec = typeof cert.id === 'string' ? CANONICAL_PARAMETRIC_FAMILIES[cert.id] : undefined;
  if (!canonicalSpec) {
    failed.push(`ID de familie parametrică necunoscut sau neautorizat în TCB: "${String(cert.id)}"`);
  } else {
    if (cert.familyName !== canonicalSpec.familyName) {
      failed.push(`familyName alterat: "${String(cert.familyName)}" !== "${canonicalSpec.familyName}"`);
    }
    if (cert.symbolicStatement !== canonicalSpec.symbolicStatement) {
      failed.push(`symbolicStatement alterat: "${String(cert.symbolicStatement)}"`);
    }
    if (cert.closedFormBound !== canonicalSpec.closedFormBound) {
      failed.push(`closedFormBound alterat: "${String(cert.closedFormBound)}" !== "${canonicalSpec.closedFormBound}"`);
    }
    if (
      !Array.isArray(cert.parameters) ||
      JSON.stringify(cert.parameters) !== JSON.stringify(canonicalSpec.parameters)
    ) {
      failed.push(`Lista de parametri alterată față de specificația canonică.`);
    }
    if (failed.length === 0) {
      passed.push(`Identitatea familiei canonice ${cert.id} și enunțul simbolic verificate.`);
    }
  }

  checks++;
  if (
    !cert.unbounded ||
    !Array.isArray(cert.steps) ||
    cert.steps.length === 0 ||
    !Array.isArray(cert.lean4UniversalRuleRefs) ||
    cert.lean4UniversalRuleRefs.length === 0
  ) {
    failed.push('Certificat parametric incomplet (lipsesc pașii simbolici sau referințele Lean 4).');
  }

  // Verify SHA-256 integrity of certificate
  checks++;
  if (
    typeof cert.id === 'string' &&
    typeof cert.familyName === 'string' &&
    Array.isArray(cert.parameters) &&
    typeof cert.parameterConstraints === 'string' &&
    typeof cert.symbolicStatement === 'string' &&
    typeof cert.closedFormBound === 'string' &&
    Array.isArray(cert.steps) &&
    Array.isArray(cert.lean4UniversalRuleRefs)
  ) {
    const expectedHash = computeParametricCertificateSha256({
      id: cert.id,
      familyName: cert.familyName,
      parameters: cert.parameters,
      parameterConstraints: cert.parameterConstraints,
      symbolicStatement: cert.symbolicStatement,
      closedFormBound: cert.closedFormBound,
      steps: cert.steps,
      lean4UniversalRuleRefs: cert.lean4UniversalRuleRefs,
    });
    if (typeof cert.certificateSha256 !== 'string' || cert.certificateSha256 !== expectedHash) {
      failed.push('Semnătura SHA-256 a certificatului parametric lipsește sau nu corespunde conținutului.');
    } else {
      passed.push(`Integritatea SHA-256 a certificatului parametric (${expectedHash.slice(0, 12)}...) verificată.`);
    }
  } else {
    failed.push('Câmpuri obligatorii lipsă pentru calculul integrității SHA-256.');
  }

  // Verify each step's Lean 4 theorem exists on disk without sorry/axiom and carries AST nodes
  if (Array.isArray(cert.steps)) {
    for (const step of cert.steps) {
      checks++;
      if (!step || typeof step.lean4RuleRef !== 'string' || !verifyLeanRuleExistsOnDisk(step.lean4RuleRef)) {
        failed.push(`Regula Lean 4 inexistentă sau neverificată pe disc la pasul ${step?.stepIndex}: ${step?.lean4RuleRef}`);
      } else {
        passed.push(`Teorema Lean 4 ${step.lean4RuleRef} verificată în lean/XilonaiRules.lean.`);
      }
      checks++;
      if (!step?.lhsAst || !step?.rhsAst) {
        failed.push(`Pasul simbolic ${step?.stepIndex} nu conține arbori AST verificabili (lhsAst / rhsAst).`);
      }
    }
  }

  // Verify spotChecksBigInt non-empty, domain validity, and AST evaluation equality on each specialization
  checks++;
  if (!Array.isArray(cert.spotChecksBigInt) || cert.spotChecksBigInt.length === 0) {
    failed.push('Lipsesc verificările de specializare BigInt.');
  } else {
    for (const sp of cert.spotChecksBigInt) {
      checks++;
      if (!sp || !sp.holds || !sp.specialization || typeof sp.specialization !== 'object') {
        failed.push(`Specializarea ${JSON.stringify(sp?.specialization)} este invalidă sau nu satisface relația.`);
        continue;
      }

      const env: Record<string, bigint> = {};
      let parseOk = true;
      for (const [kName, vStr] of Object.entries(sp.specialization)) {
        const p = parseStrictBigInt(vStr);
        if (p.ok === false) {
          failed.push(`Valoare BigInt invalidă pentru parametrul ${kName}: ${p.error}`);
          parseOk = false;
        } else {
          env[kName] = p.value;
        }
      }
      if (!parseOk) continue;

      if (cert.id === 'PARAM_PROOF_MERSENNE_BRAUER_UNBOUNDED') {
        const k = env.k;
        const m = env.m;
        const d = env.d;
        if (k === undefined || m === undefined || d === undefined || k < 2n || m < 1n || d < 1n || m + d !== k) {
          failed.push(`Descompunere în afara domeniului pentru Mersenne Brauer: k=${k}, m=${m}, d=${d}.`);
          continue;
        }
        const lhs = ((1n << m) - 1n) * (1n << d) + ((1n << d) - 1n);
        const rhs = (1n << k) - 1n;
        if (lhs !== rhs || hammingBigTcb(rhs) !== Number(k)) {
          failed.push(`Identitatea Brauer eșuată în TCB pentru k=${k}.`);
          continue;
        }
      } else if (cert.id === 'PARAM_PROOF_SPARSE_3POW_UNBOUNDED') {
        const a = env.a;
        const b = env.b;
        const c = env.c;
        if (a === undefined || b === undefined || c === undefined || !(a > b && b > c && c >= 0n)) {
          failed.push(`Exponenți în afara domeniului a > b > c >= 0: a=${a}, b=${b}, c=${c}.`);
          continue;
        }
        const val = (1n << a) + (1n << b) + (1n << c);
        if (hammingBigTcb(val) !== 3) {
          failed.push(`Ponderea Hamming != 3 pentru 2^${a}+2^${b}+2^${c}.`);
          continue;
        }
      }

      // Evaluate every step's lhsAst == rhsAst on the specialization environment
      if (Array.isArray(cert.steps)) {
        for (const step of cert.steps) {
          if (!step.lhsAst || !step.rhsAst) continue;
          const lhsEval = evaluateSymbolicAstBigInt(step.lhsAst, env);
          const rhsEval = evaluateSymbolicAstBigInt(step.rhsAst, env);
          if (lhsEval.ok === false || rhsEval.ok === false) {
            failed.push(
              `Eroare la evaluarea AST în pasul ${step.stepIndex}: ${lhsEval.ok === false ? lhsEval.error : rhsEval.ok === false ? rhsEval.error : ''}`
            );
          } else if (lhsEval.value !== rhsEval.value) {
            failed.push(
              `Egalitatea AST eșuată la pasul ${step.stepIndex} pentru ${JSON.stringify(sp.specialization)}: ${lhsEval.value} !== ${rhsEval.value}`
            );
          }
        }
      }
      passed.push(`Specializarea BigInt și evaluarea AST pentru ${JSON.stringify(sp.specialization)} au trecut.`);
    }
  }

  const isOk = failed.length === 0;
  return {
    checker: 'XILONAI-MINIMAL-TCB/2.0',
    status: isOk ? 'VALID' : 'INVALID',
    valid: isOk,
    verified: isOk,
    checksPerformed: checks,
    passedChecks: passed,
    failedChecks: failed,
    details: isOk
      ? `TCB v2.0 a verificat ${checks} condiții simbolice, egalități AST, integritatea SHA-256 și regulile Lean 4 pe disc.`
      : failed.join(' | '),
  };
}

/**
 * Self-contained pure RUP check on a CNF + extra unit assumptions + RUP clause sequence.
 * Computes full unit-propagation fixpoint and verifies that each clause is a Reverse Unit Propagation consequence
 * and that the final derived clause matches the target refutation clause (defaulting to empty clause []).
 */
function trustedCheckRup(
  baseClauses: number[][],
  rupClauses: number[][],
  targetClause: number[] = []
): boolean {
  if (rupClauses.length === 0) return false;
  const db: number[][] = baseClauses.map((c) => [...c]);

  const impliesContradiction = (targetNegatedLits: number[]): boolean => {
    const assign = new Map<number, boolean>();
    for (const lit of targetNegatedLits) {
      const v = Math.abs(lit);
      const val = lit > 0;
      const prev = assign.get(v);
      if (prev !== undefined && prev !== val) return true;
      assign.set(v, val);
    }

    let changed = true;
    while (changed) {
      changed = false;
      for (const cl of db) {
        let sat = false;
        let unassignedCount = 0;
        let lastUnassigned = 0;
        for (const l of cl) {
          const v = Math.abs(l);
          const a = assign.get(v);
          if (a === undefined) {
            unassignedCount++;
            lastUnassigned = l;
          } else if ((l > 0 && a) || (l < 0 && !a)) {
            sat = true;
            break;
          }
        }
        if (sat) continue;
        if (unassignedCount === 0) return true;
        if (unassignedCount === 1) {
          const v = Math.abs(lastUnassigned);
          const val = lastUnassigned > 0;
          const prev = assign.get(v);
          if (prev !== undefined && prev !== val) return true;
          if (prev === undefined) {
            assign.set(v, val);
            changed = true;
          }
        }
      }
    }
    return false;
  };

  for (const cl of rupClauses) {
    const negLits = cl.map((l) => -l);
    if (!impliesContradiction(negLits)) return false;
    db.push([...cl]);
  }

  const last = rupClauses[rupClauses.length - 1];
  if (last.length !== targetClause.length) return false;
  const normLast = [...last].sort((a, b) => a - b);
  const normTarget = [...targetClause].sort((a, b) => a - b);
  return normLast.every((v, idx) => v === normTarget[idx]);
}

/**
 * Minimal TCB Verifier for Incremental Proof Trees (v2.0):
 * - Returns UNKNOWN if tree.status === 'IN_PROGRESS'
 * - Rejects literal 0 / -0 or out-of-range literals in decision branches
 * - Rejects blank lines or malformed syntax in local/global RUP steps
 * - Verifies SAT status against an explicit satisfying assignment model + SAT_FOUND leaf
 * - Verifies EVERY CERTIFIED_UNSAT leaf mathematically via full local RUP propagation
 */
export function trustedVerifyIncrementalProofTree(
  cnf: DimacsCnf,
  tree: IncrementalProofTree
): TcbVerificationResult {
  const passed: string[] = [];
  const failed: string[] = [];
  let checks = 0;

  if (!tree || typeof tree !== 'object' || !tree.nodes || typeof tree.nodes !== 'object') {
    return {
      checker: 'XILONAI-MINIMAL-TCB/2.0',
      status: 'INVALID',
      valid: false,
      verified: false,
      checksPerformed: 1,
      passedChecks: [],
      failedChecks: ['Arborele incremental este nul sau invalid.'],
      details: 'Arbore invalid.',
    };
  }

  if (tree.status === 'IN_PROGRESS') {
    return {
      checker: 'XILONAI-MINIMAL-TCB/2.0',
      status: 'UNKNOWN',
      valid: false,
      verified: false,
      checksPerformed: 1,
      passedChecks: [],
      failedChecks: ['Arborele de demonstrație este IN_PROGRESS (incomplet); rezultatul verificării este UNKNOWN.'],
      details: 'Verificare nefinalizată (IN_PROGRESS -> UNKNOWN).',
    };
  }

  const root = tree.nodes[tree.rootId];
  checks++;
  if (!root || root.decisionLiteral !== null || root.parentId !== null) {
    failed.push('Nodul rădăcină lipsește sau are decisionLiteral/parentId nenul.');
  } else {
    passed.push('Nodul rădăcină validat.');
  }

  const visiting = new Set<string>();
  const visited = new Set<string>();
  const satLeafAssumptions: number[][] = [];

  const isInvalidDecisionLiteral = (lit: number | null): boolean => {
    if (lit === null) return true;
    if (!Number.isSafeInteger(lit) || lit === 0 || Object.is(lit, -0)) return true;
    if (Math.abs(lit) > cnf.numVars) return true;
    return false;
  };

  const checkNode = (nodeId: string, assumptions: number[]) => {
    checks++;
    if (visiting.has(nodeId)) {
      failed.push(`Ciclu detectat în arborele de demonstrație la nodul ${nodeId}.`);
      return;
    }
    if (visited.has(nodeId)) return;
    const node = tree.nodes[nodeId];
    if (!node) {
      failed.push(`Nod referit inexistent: ${nodeId}.`);
      return;
    }

    visiting.add(nodeId);
    if (node.childrenIds.length > 0) {
      if (node.childrenIds.length !== 2) {
        failed.push(`Nodul intern ${nodeId} nu are exact 2 ramuri.`);
      } else {
        const left = tree.nodes[node.childrenIds[0]];
        const right = tree.nodes[node.childrenIds[1]];
        if (!left || !right) {
          failed.push(`Copiii nodului ${nodeId} lipsesc.`);
        } else {
          if (left.parentId !== nodeId || right.parentId !== nodeId) {
            failed.push(`Inconsistență parentId la copiii nodului ${nodeId}.`);
          }
          if (
            isInvalidDecisionLiteral(left.decisionLiteral) ||
            isInvalidDecisionLiteral(right.decisionLiteral)
          ) {
            failed.push(
              `Literal de ramificare invalid (0, -0 sau în afara domeniului 1..${cnf.numVars}) la copiii nodului ${nodeId}.`
            );
          } else if (left.decisionLiteral !== -right.decisionLiteral!) {
            failed.push(`Ramificarea din ${nodeId} nu este complementară (±lit).`);
          } else {
            checkNode(left.nodeId, [...assumptions, left.decisionLiteral!]);
            checkNode(right.nodeId, [...assumptions, right.decisionLiteral!]);
          }
        }
      }
    } else if (node.status === 'CERTIFIED_UNSAT') {
      checks++;
      if (!Array.isArray(node.rupSteps) || node.rupSteps.length === 0) {
        failed.push(`Frunza ${nodeId} marcată CERTIFIED_UNSAT nu are pași RUP.`);
      } else {
        const parsedLeafSteps: number[][] = [];
        let syntaxOk = true;
        for (let idx = 0; idx < node.rupSteps.length; idx++) {
          const p = parseStrictRupLine(node.rupSteps[idx], cnf.numVars);
          if (p.ok === false) {
            failed.push(`Sintaxă RUP invalidă în frunza ${nodeId} la linia ${idx + 1}: ${p.error}`);
            syntaxOk = false;
            break;
          }
          parsedLeafSteps.push(p.lits);
        }
        if (syntaxOk) {
          const expectedRefutationClause = assumptions.map((a) => -a);
          // Verify local RUP derivation mathematically under the branch unit assumptions!
          const localBaseClauses = [...cnf.clauses, ...assumptions.map((a) => [a])];
          // Under unit assumptions [a_1], ..., [a_k], deriving the negated assumptions clause (-a_1 v ... v -a_k)
          // or empty clause [] must be a valid RUP deduction!
          const lastClause = parsedLeafSteps[parsedLeafSteps.length - 1];
          const matchesNegAssumptions =
            lastClause.length === expectedRefutationClause.length &&
            [...lastClause].sort((x, y) => x - y).every((v, i) => v === [...expectedRefutationClause].sort((x, y) => x - y)[i]);
          if (!matchesNegAssumptions) {
            failed.push(
              `Frunza ${nodeId} nu se încheie cu clauza de refutare a ipotezelor ramurii (${expectedRefutationClause.join(' ')} 0).`
            );
          } else if (!trustedCheckRup(localBaseClauses, parsedLeafSteps, expectedRefutationClause)) {
            failed.push(`Demonstrația RUP locală din frunza CERTIFIED_UNSAT ${nodeId} este matematic INVALIDĂ.`);
          } else {
            passed.push(`Frunza CERTIFIED_UNSAT ${nodeId} verificată matematic prin RUP local.`);
          }
        }
      }
    } else if (node.status === 'SAT_FOUND') {
      satLeafAssumptions.push(assumptions);
      if (tree.status === 'UNSAT') {
        failed.push(`Arborele este marcat UNSAT, dar frunza ${nodeId} are status SAT_FOUND.`);
      }
    } else if (tree.status === 'UNSAT') {
      failed.push(`Arborele este marcat UNSAT, dar frunza ${nodeId} are status ${node.status}.`);
    }
    visiting.delete(nodeId);
    visited.add(nodeId);
  };

  if (root) {
    checkNode(tree.rootId, []);
  }

  if (tree.status === 'SAT') {
    checks++;
    if (!Array.isArray(tree.model) || tree.model.length === 0) {
      failed.push('Statutul SAT necesită un martor (model) nevid și verificabil.');
    } else {
      const assign = new Map<number, boolean>();
      let modelSyntaxOk = true;
      for (const lit of tree.model) {
        if (!Number.isSafeInteger(lit) || lit === 0 || Object.is(lit, -0) || Math.abs(lit) > cnf.numVars) {
          failed.push(`Literal invalid în modelul SAT: ${String(lit)}`);
          modelSyntaxOk = false;
          break;
        }
        const v = Math.abs(lit);
        const val = lit > 0;
        const prev = assign.get(v);
        if (prev !== undefined && prev !== val) {
          failed.push(`Modelul SAT conține asignări contradictorii pentru variabila ${v}.`);
          modelSyntaxOk = false;
          break;
        }
        assign.set(v, val);
      }
      if (modelSyntaxOk) {
        for (let cIdx = 0; cIdx < cnf.clauses.length; cIdx++) {
          const cl = cnf.clauses[cIdx];
          const sat = cl.some((lit) => {
            const a = assign.get(Math.abs(lit));
            return a !== undefined && ((lit > 0 && a) || (lit < 0 && !a));
          });
          if (!sat) {
            failed.push(`Modelul SAT falsifică clauza #${cIdx + 1} (${cl.join(' ')} 0).`);
            break;
          }
        }
        if (satLeafAssumptions.length === 0) {
          failed.push('Arborele SAT nu conține nicio frunză cu statutul SAT_FOUND.');
        } else {
          const consistentLeaf = satLeafAssumptions.some((assump) =>
            assump.every((lit) => {
              const a = assign.get(Math.abs(lit));
              return a !== undefined && ((lit > 0 && a) || (lit < 0 && !a));
            })
          );
          if (!consistentLeaf) {
            failed.push('Modelul SAT nu este consistent cu ipotezele niciunei frunze SAT_FOUND.');
          } else {
            passed.push('Martorul SAT verificat complet pe toate clauzele și pe frunza SAT_FOUND.');
          }
        }
      }
    }
  } else if (tree.status === 'UNSAT') {
    checks++;
    if (!Array.isArray(tree.globalRupSteps) || tree.globalRupSteps.length === 0) {
      failed.push('Arborele UNSAT nu conține pași globali RUP (globalRupSteps vid).');
    } else {
      const parsedGlobal: number[][] = [];
      let globalSyntaxOk = true;
      for (let idx = 0; idx < tree.globalRupSteps.length; idx++) {
        const p = parseStrictRupLine(tree.globalRupSteps[idx], cnf.numVars);
        if (p.ok === false) {
          failed.push(`Sintaxă RUP globală invalidă la linia ${idx + 1}: ${p.error}`);
          globalSyntaxOk = false;
          break;
        }
        parsedGlobal.push(p.lits);
      }
      if (globalSyntaxOk) {
        if (!trustedCheckRup(cnf.clauses, parsedGlobal, [])) {
          failed.push('Certificatul global RUP asamblat al arborelui nu derivă clauza vidă ⊥.');
        } else {
          passed.push('Certificatul global RUP derivă matematic clauza vidă ⊥.');
        }
      }
    }
  } else {
    failed.push(`Statut necunoscut al arborelui: ${String(tree.status)}`);
  }

  const isOk = failed.length === 0;
  return {
    checker: 'XILONAI-MINIMAL-TCB/2.0',
    status: isOk ? 'VALID' : 'INVALID',
    valid: isOk,
    verified: isOk,
    checksPerformed: checks,
    passedChecks: passed,
    failedChecks: failed,
    details: isOk
      ? `TCB v2.0 a verificat aciclicitatea arborelui, ramificările ±lit și validitatea matematică pe ${visited.size} noduri.`
      : failed.join(' | '),
  };
}
