/**
 * XILONAI — STANDALONE INDEPENDENT POLYNOMIAL CALCULUS PROOF VERIFIER (F_2 & Q)
 * Zero dependency on algebraicAndHybridEngine.ts (completely separate checker).
 * Independently verifies full algebraic derivation traces:
 *   - CLAUSE_AXIOM: exact multilinear expansion of CNF clause over F_2 or Q
 *   - BOOLEAN_AXIOM: explicit x_v^2 - x_v = 0 ideal generator
 *   - LINEAR_COMB: exact alpha * P_a + beta * P_b
 *   - MUL_VAR: exact x_v * P_a reduced explicitly modulo boolean axiom x_v^2 - x_v = 0
 *   - SCALE: exact alpha * P_a (alpha != 0)
 *   - Contradiction check: contradictionStepId must evaluate to constant polynomial 1 = 0.
 * Never sets verified=true unless every single step and SHA-256 digest pass independent replay.
 */

import crypto from 'crypto';
import type { DimacsCnf } from '../engine/cdclSolver';

export type PcField = 'F2' | 'Q';

export interface PcTerm {
  /** Sorted 1-based variable indices; [] represents the constant monomial 1. */
  mono: number[];
  /** Exact canonical coefficient: "1" in F_2, or canonical "p" / "p/q" in Q. */
  coeff: string;
}

export type PcProofStep =
  | {
      id: number;
      op: 'CLAUSE_AXIOM';
      clauseIndex: number;
      clauseLiterals: number[];
      poly: PcTerm[];
    }
  | {
      id: number;
      op: 'BOOLEAN_AXIOM';
      varIndex: number;
      symbolicExpr: string;
    }
  | {
      id: number;
      op: 'LINEAR_COMB';
      leftId: number;
      rightId: number;
      leftScale: string;
      rightScale: string;
      poly: PcTerm[];
    }
  | {
      id: number;
      op: 'MUL_VAR';
      sourceId: number;
      varIndex: number;
      booleanAxiomStepId: number;
      booleanReducedMonomialsCount: number;
      poly: PcTerm[];
    }
  | {
      id: number;
      op: 'SCALE';
      sourceId: number;
      scale: string;
      poly: PcTerm[];
    };

export interface PolynomialCalculusProofCertificate {
  formatVersion: 'xilonai-pc-proof/2.0';
  field: PcField;
  numVars: number;
  numClauses: number;
  maxDegreeObserved: number;
  booleanAxiomsDeclared: string[];
  steps: PcProofStep[];
  contradictionStepId: number;
  proofSha256: string;
}

export interface PcIndependentVerificationResult {
  verifier: 'XILONAI-STANDALONE-PC-CHECKER/2.0';
  executed: boolean;
  verified: boolean;
  field: PcField;
  stepsChecked: number;
  maxDegreeChecked: number;
  booleanReductionsChecked: number;
  derivesConstantOne: boolean;
  sha256Match: boolean;
  reason: string;
}

// ============================================================================
// INDEPENDENT EXACT RATIONAL ARITHMETIC (LOCAL TO VERIFIER, ZERO SHARED SOLVER CODE)
// ============================================================================

function gcdBig(a: bigint, b: bigint): bigint {
  let x = a < 0n ? -a : a;
  let y = b < 0n ? -b : b;
  while (y !== 0n) {
    const t = x % y;
    x = y;
    y = t;
  }
  return x;
}

interface StandaloneRat {
  n: bigint;
  d: bigint;
}

function makeRat(n: bigint, d: bigint = 1n): StandaloneRat {
  if (d === 0n) throw new Error('Division by zero in standalone PC verifier');
  if (n === 0n) return { n: 0n, d: 1n };
  let nn = n;
  let dd = d;
  if (dd < 0n) {
    nn = -nn;
    dd = -dd;
  }
  const g = gcdBig(nn, dd);
  return { n: nn / g, d: dd / g };
}

function parseStandaloneRat(raw: string): StandaloneRat {
  const s = raw.trim();
  const m = s.match(/^(-?(?:0|[1-9][0-9]*))(?:\/([1-9][0-9]*))?$/);
  if (!m) throw new Error(`Invalid rational token in PC proof: "${raw}"`);
  return makeRat(BigInt(m[1]), m[2] ? BigInt(m[2]) : 1n);
}

function ratToStr(r: StandaloneRat): string {
  return r.d === 1n ? r.n.toString() : `${r.n.toString()}/${r.d.toString()}`;
}

function ratAdd(a: StandaloneRat, b: StandaloneRat): StandaloneRat {
  return makeRat(a.n * b.d + b.n * a.d, a.d * b.d);
}

function ratMul(a: StandaloneRat, b: StandaloneRat): StandaloneRat {
  return makeRat(a.n * b.n, a.d * b.d);
}

function ratEq(a: StandaloneRat, b: StandaloneRat): boolean {
  return a.n === b.n && a.d === b.d;
}

// ============================================================================
// CANONICAL MULTILINEAR POLYNOMIAL REPRESENTATION & HASHING
// ============================================================================

function monoKey(mono: number[]): string {
  return mono.join(',');
}

function canonicalizeMono(mono: number[], numVars: number): number[] {
  const seen = new Set<number>();
  for (const v of mono) {
    if (!Number.isInteger(v) || v < 1 || v > numVars) {
      throw new Error(`Invalid variable index ${v} in monomial (numVars=${numVars})`);
    }
    if (seen.has(v)) {
      throw new Error(`Non-multilinear duplicate variable ${v} in reduced monomial`);
    }
    seen.add(v);
  }
  return Array.from(seen).sort((a, b) => a - b);
}

type PolyMap = Map<string, { mono: number[]; coeff: StandaloneRat }>;

function termsToPolyMap(terms: PcTerm[], field: PcField, numVars: number): PolyMap {
  const map: PolyMap = new Map();
  for (const t of terms) {
    const canonMono = canonicalizeMono(t.mono, numVars);
    const key = monoKey(canonMono);
    if (map.has(key)) {
      throw new Error(`Duplicate monomial "${key}" in polynomial step`);
    }
    let c = parseStandaloneRat(t.coeff);
    if (field === 'F2') {
      if (c.d !== 1n || (c.n !== 0n && c.n !== 1n)) {
        throw new Error(`Invalid F_2 coefficient "${t.coeff}" (must be "1")`);
      }
    }
    if (c.n === 0n) {
      throw new Error(`Explicit zero-coefficient term forbidden in canonical polynomial`);
    }
    map.set(key, { mono: canonMono, coeff: c });
  }
  return map;
}

function polysEqual(a: PolyMap, b: PolyMap): boolean {
  if (a.size !== b.size) return false;
  for (const [k, va] of a.entries()) {
    const vb = b.get(k);
    if (!vb || !ratEq(va.coeff, vb.coeff)) return false;
  }
  return true;
}

function addScaledMaps(a: PolyMap, sa: StandaloneRat, b: PolyMap, sb: StandaloneRat, field: PcField): PolyMap {
  const out: PolyMap = new Map();
  const accumulate = (src: PolyMap, sc: StandaloneRat) => {
    if (sc.n === 0n) return;
    for (const [k, entry] of src.entries()) {
      const prod = ratMul(entry.coeff, sc);
      const prev = out.get(k)?.coeff ?? makeRat(0n);
      let next = ratAdd(prev, prod);
      if (field === 'F2') {
        const mod2 = ((next.n % 2n) + 2n) % 2n;
        next = makeRat(mod2);
      }
      if (next.n === 0n) out.delete(k);
      else out.set(k, { mono: entry.mono, coeff: next });
    }
  };
  accumulate(a, sa);
  accumulate(b, sb);
  return out;
}

function mulVarModuloBoolean(
  src: PolyMap,
  varIndex: number,
  field: PcField
): { poly: PolyMap; reducedCount: number } {
  const out: PolyMap = new Map();
  let reducedCount = 0;
  for (const entry of src.values()) {
    const hasVar = entry.mono.includes(varIndex);
    if (hasVar) reducedCount++;
    const nextMono = hasVar ? entry.mono : [...entry.mono, varIndex].sort((x, y) => x - y);
    const key = monoKey(nextMono);
    const prev = out.get(key)?.coeff ?? makeRat(0n);
    let next = ratAdd(prev, entry.coeff);
    if (field === 'F2') {
      const mod2 = ((next.n % 2n) + 2n) % 2n;
      next = makeRat(mod2);
    }
    if (next.n === 0n) out.delete(key);
    else out.set(key, { mono: nextMono, coeff: next });
  }
  return { poly: out, reducedCount };
}

function expandClauseToPoly(clause: number[], field: PcField): PolyMap {
  // Clause falsified iff EVERY literal is false:
  //   lit > 0 (+x_v) => factor (1 - x_v) over Q, or (1 + x_v) over F_2
  //   lit < 0 (-x_v) => factor (x_v)
  const uniq = Array.from(new Set(clause));
  // If tautological clause contains both +v and -v, product modulo x^2-x is identically 0
  if (uniq.some((l) => uniq.includes(-l))) {
    return new Map();
  }
  let cur: PolyMap = new Map([['', { mono: [], coeff: makeRat(1n) }]]);
  for (const lit of uniq) {
    const v = Math.abs(lit);
    const multiplied = mulVarModuloBoolean(cur, v, field).poly;
    if (lit > 0) {
      // cur * (1 - x_v) in Q  OR  cur * (1 + x_v) in F_2
      cur = addScaledMaps(cur, makeRat(1n), multiplied, field === 'F2' ? makeRat(1n) : makeRat(-1n), field);
    } else {
      cur = multiplied;
    }
  }
  return cur;
}

export function computePcProofSha256(cert: Omit<PolynomialCalculusProofCertificate, 'proofSha256'>): string {
  return crypto.createHash('sha256').update(JSON.stringify(cert), 'utf-8').digest('hex');
}

/**
 * Completely standalone, independent replay verifier for Polynomial Calculus certificates over F_2 and Q.
 */
export function verifyPolynomialCalculusProofIndependently(
  cnf: DimacsCnf,
  cert: PolynomialCalculusProofCertificate | null | undefined
): PcIndependentVerificationResult {
  if (!cert || cert.formatVersion !== 'xilonai-pc-proof/2.0') {
    return {
      verifier: 'XILONAI-STANDALONE-PC-CHECKER/2.0',
      executed: true,
      verified: false,
      field: cert?.field ?? 'F2',
      stepsChecked: 0,
      maxDegreeChecked: 0,
      booleanReductionsChecked: 0,
      derivesConstantOne: false,
      sha256Match: false,
      reason: 'Certificat Polynomial Calculus lipsă sau versiune de format invalidă.',
    };
  }

  const { proofSha256, ...body } = cert;
  const expectedSha = computePcProofSha256(body);
  const sha256Match = proofSha256 === expectedSha && proofSha256.length === 64;
  if (!sha256Match) {
    return {
      verifier: 'XILONAI-STANDALONE-PC-CHECKER/2.0',
      executed: true,
      verified: false,
      field: cert.field,
      stepsChecked: 0,
      maxDegreeChecked: 0,
      booleanReductionsChecked: 0,
      derivesConstantOne: false,
      sha256Match: false,
      reason: 'SHA-256 al certificatului Polynomial Calculus nu corespunde pașilor algebrici (posibilă alterare).',
    };
  }

  if (cert.numVars !== cnf.numVars || cert.numClauses !== cnf.clauses.length) {
    return {
      verifier: 'XILONAI-STANDALONE-PC-CHECKER/2.0',
      executed: true,
      verified: false,
      field: cert.field,
      stepsChecked: 0,
      maxDegreeChecked: 0,
      booleanReductionsChecked: 0,
      derivesConstantOne: false,
      sha256Match,
      reason: `Dimensiunile formulei nu coincid (cert: ${cert.numVars}v/${cert.numClauses}c vs CNF: ${cnf.numVars}v/${cnf.clauses.length}c).`,
    };
  }

  const derivedPolys = new Map<number, PolyMap>();
  const booleanAxioms = new Map<number, number>(); // stepId -> varIndex
  let maxDeg = 0;
  let boolRedTotal = 0;

  try {
    for (let i = 0; i < cert.steps.length; i++) {
      const step = cert.steps[i];
      if (!Number.isInteger(step.id) || step.id < 1 || derivedPolys.has(step.id) || booleanAxioms.has(step.id)) {
        return {
          verifier: 'XILONAI-STANDALONE-PC-CHECKER/2.0',
          executed: true,
          verified: false,
          field: cert.field,
          stepsChecked: i,
          maxDegreeChecked: maxDeg,
          booleanReductionsChecked: boolRedTotal,
          derivesConstantOne: false,
          sha256Match,
          reason: `ID de pas PC invalid sau duplicat: ${step.id}.`,
        };
      }

      if (step.op === 'BOOLEAN_AXIOM') {
        if (!Number.isInteger(step.varIndex) || step.varIndex < 1 || step.varIndex > cnf.numVars) {
          throw new Error(`Axiomă booleană invalidă pentru variabila ${step.varIndex}`);
        }
        if (step.symbolicExpr !== `x_${step.varIndex}^2 - x_${step.varIndex} = 0`) {
          throw new Error(`Expresie axiomă booleană necanonică: ${step.symbolicExpr}`);
        }
        booleanAxioms.set(step.id, step.varIndex);
        continue;
      }

      const claimed = termsToPolyMap(step.poly, cert.field, cnf.numVars);
      for (const entry of claimed.values()) {
        if (entry.mono.length > maxDeg) maxDeg = entry.mono.length;
      }

      let expected: PolyMap;
      if (step.op === 'CLAUSE_AXIOM') {
        const cl = cnf.clauses[step.clauseIndex];
        if (!cl) throw new Error(`Index clauză invalid: ${step.clauseIndex}`);
        if (cl.length !== step.clauseLiterals.length || cl.some((l, idx) => l !== step.clauseLiterals[idx])) {
          throw new Error(`Literalii clauzei ${step.clauseIndex} nu coincid cu formula DIMACS sursă.`);
        }
        expected = expandClauseToPoly(cl, cert.field);
      } else if (step.op === 'LINEAR_COMB') {
        const left = derivedPolys.get(step.leftId);
        const right = derivedPolys.get(step.rightId);
        if (!left || !right) {
          throw new Error(`Pas LINEAR_COMB ${step.id} referă antecedenți inexistenți (${step.leftId}, ${step.rightId}).`);
        }
        const ls = parseStandaloneRat(step.leftScale);
        const rs = parseStandaloneRat(step.rightScale);
        expected = addScaledMaps(left, ls, right, rs, cert.field);
      } else if (step.op === 'MUL_VAR') {
        const src = derivedPolys.get(step.sourceId);
        if (!src) throw new Error(`Pas MUL_VAR ${step.id} referă antecedent inexistent (${step.sourceId}).`);
        const axVar = booleanAxioms.get(step.booleanAxiomStepId);
        if (axVar !== step.varIndex) {
          throw new Error(
            `Pas MUL_VAR ${step.id} nu citează axioma booleană corectă x_${step.varIndex}^2 - x_${step.varIndex} = 0.`
          );
        }
        const mulRes = mulVarModuloBoolean(src, step.varIndex, cert.field);
        if (mulRes.reducedCount !== step.booleanReducedMonomialsCount) {
          throw new Error(
            `Numărul de reduceri booleene raportat (${step.booleanReducedMonomialsCount}) diferă de cel real (${mulRes.reducedCount}) la pasul ${step.id}.`
          );
        }
        boolRedTotal += mulRes.reducedCount;
        expected = mulRes.poly;
      } else if (step.op === 'SCALE') {
        const src = derivedPolys.get(step.sourceId);
        if (!src) throw new Error(`Pas SCALE ${step.id} referă antecedent inexistent (${step.sourceId}).`);
        const sc = parseStandaloneRat(step.scale);
        if (sc.n === 0n) throw new Error(`Scalar nul nepermis la pasul SCALE ${step.id}.`);
        expected = addScaledMaps(src, sc, new Map(), makeRat(0n), cert.field);
      } else {
        throw new Error(`Operație PC necunoscută la pasul ${(step as { id: number }).id}`);
      }

      if (!polysEqual(claimed, expected)) {
        return {
          verifier: 'XILONAI-STANDALONE-PC-CHECKER/2.0',
          executed: true,
          verified: false,
          field: cert.field,
          stepsChecked: i,
          maxDegreeChecked: maxDeg,
          booleanReductionsChecked: boolRedTotal,
          derivesConstantOne: false,
          sha256Match,
          reason: `Neconcordanță algebrică exactă la pasul ${step.id} (${step.op}).`,
        };
      }

      derivedPolys.set(step.id, claimed);
    }

    const finalPoly = derivedPolys.get(cert.contradictionStepId);
    const onePoly: PolyMap = new Map([['', { mono: [], coeff: makeRat(1n) }]]);
    const derivesConstantOne = Boolean(finalPoly && polysEqual(finalPoly, onePoly));
    if (!derivesConstantOne) {
      return {
        verifier: 'XILONAI-STANDALONE-PC-CHECKER/2.0',
        executed: true,
        verified: false,
        field: cert.field,
        stepsChecked: cert.steps.length,
        maxDegreeChecked: maxDeg,
        booleanReductionsChecked: boolRedTotal,
        derivesConstantOne: false,
        sha256Match,
        reason: `Pasul final ${cert.contradictionStepId} nu derivează polinomul constant 1 = 0.`,
      };
    }

    return {
      verifier: 'XILONAI-STANDALONE-PC-CHECKER/2.0',
      executed: true,
      verified: true,
      field: cert.field,
      stepsChecked: cert.steps.length,
      maxDegreeChecked: maxDeg,
      booleanReductionsChecked: boolRedTotal,
      derivesConstantOne: true,
      sha256Match: true,
      reason: `Demonstrație Polynomial Calculus (${cert.field}) verificată independent cap-coadă: ${cert.steps.length} pași algebrici, grad max ${maxDeg}, ${boolRedTotal} reduceri booleene x_i^2=x_i, contradicție finală 1 = 0 confirmată.`,
    };
  } catch (err) {
    return {
      verifier: 'XILONAI-STANDALONE-PC-CHECKER/2.0',
      executed: true,
      verified: false,
      field: cert.field,
      stepsChecked: 0,
      maxDegreeChecked: maxDeg,
      booleanReductionsChecked: boolRedTotal,
      derivesConstantOne: false,
      sha256Match,
      reason: `Eroare la verificarea independentă PC: ${(err as Error).message}`,
    };
  }
}

export function serializePolyQMapToTerms(poly: Map<string, { toString(): string }>): PcTerm[] {
  return Array.from(poly.entries())
    .map(([k, c]) => ({
      mono: k === '' ? [] : k.split(',').map(Number),
      coeff: c.toString(),
    }))
    .sort((a, b) => a.mono.length - b.mono.length || a.mono.join(',').localeCompare(b.mono.join(',')));
}

export function serializePolyF2SetToTerms(poly: Set<string>): PcTerm[] {
  return Array.from(poly.values())
    .map((k) => ({
      mono: k === '' ? [] : k.split(',').map(Number),
      coeff: '1',
    }))
    .sort((a, b) => a.mono.length - b.mono.length || a.mono.join(',').localeCompare(b.mono.join(',')));
}

export { ratToStr };
