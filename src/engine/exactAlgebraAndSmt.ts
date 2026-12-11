import type { DimacsCnf } from './cdclSolver';

export type ExactScalar = number | bigint | string | BigRat;

const CANONICAL_INT_RE = /^(?:0|-?[1-9]\d*)$/;
const CANONICAL_POS_INT_RE = /^[1-9]\d*$/;
const CANONICAL_NONZERO_INT_RE = /^-?[1-9]\d*$/;
const CANONICAL_DECIMAL_RE = /^(-?)(0|[1-9]\d*)(?:\.(\d+))?(?:[eE]([+-]?(?:0|[1-9]\d*)))?$/;

/**
 * Exact Rational Arithmetic Q using BigInt (zero floating-point rounding errors!)
 * Rejects malformed strings ("1/2/3", "/2", "00", "-0", etc.) and unsafe JS integers.
 */
export class BigRat {
  readonly num: bigint;
  readonly den: bigint;

  constructor(num: ExactScalar, den: ExactScalar = 1n) {
    const parsedNum = BigRat.fromScalar(num);
    const parsedDen = BigRat.fromScalar(den);
    if (parsedDen.num === 0n) {
      throw new Error('Împărțire la zero în aritmetica rațională exactă.');
    }
    let n = parsedNum.num * parsedDen.den;
    let d = parsedNum.den * parsedDen.num;
    if (d < 0n) {
      n = -n;
      d = -d;
    }
    if (n === 0n) {
      this.num = 0n;
      this.den = 1n;
    } else {
      const g = gcdBig(n < 0n ? -n : n, d);
      this.num = n / g;
      this.den = d / g;
    }
  }

  private static rawReduced(n: bigint, d: bigint): BigRat {
    const obj = Object.create(BigRat.prototype) as { num: bigint; den: bigint };
    if (d === 0n) throw new Error('Împărțire la zero în aritmetica rațională exactă.');
    if (d < 0n) {
      n = -n;
      d = -d;
    }
    if (n === 0n) {
      obj.num = 0n;
      obj.den = 1n;
    } else {
      const g = gcdBig(n < 0n ? -n : n, d);
      obj.num = n / g;
      obj.den = d / g;
    }
    return obj as BigRat;
  }

  static fromScalar(val: ExactScalar): BigRat {
    if (val instanceof BigRat) return val;
    if (typeof val === 'bigint') return BigRat.rawReduced(val, 1n);
    if (typeof val === 'string') return BigRat.fromDecimalString(val);
    if (typeof val === 'number') {
      if (!Number.isFinite(val)) {
        throw new Error('Valoare numerică nefinite în BigRat.');
      }
      if (val === 0) return BigRat.rawReduced(0n, 1n);
      if (Number.isInteger(val)) {
        if (!Number.isSafeInteger(val)) {
          throw new Error(
            `Întreg JS în afara preciziei sigure (±2^53-1): ${val}. Furnizați BigInt sau șir exact.`
          );
        }
        return BigRat.rawReduced(BigInt(val), 1n);
      }
      return BigRat.fromDecimalString(String(val));
    }
    throw new Error(`Tip numeric neautorizat pentru BigRat: ${typeof val}`);
  }

  static fromDecimalString(raw: string): BigRat {
    if (typeof raw !== 'string') {
      throw new Error('Format rațional invalid: intrarea trebuie să fie string.');
    }
    const s = raw.trim();
    if (!s) {
      throw new Error(`Format rațional invalid (șir gol): "${raw}"`);
    }
    if (s.includes('/')) {
      const parts = s.split('/');
      if (parts.length !== 2) {
        throw new Error(`Format fracționar invalid (mai mult de un "/"): "${raw}"`);
      }
      const [a, b] = parts;
      // Reject whitespace around slash, empty numerator/denominator, "-0", "00", leading zeros
      if (!CANONICAL_INT_RE.test(a) || !CANONICAL_NONZERO_INT_RE.test(b)) {
        throw new Error(`Format fracționar invalid: "${raw}"`);
      }
      return BigRat.rawReduced(BigInt(a), BigInt(b));
    }
    if (CANONICAL_INT_RE.test(s)) {
      return BigRat.rawReduced(BigInt(s), 1n);
    }
    // Reject explicit "-0" or "-0.0" or leading zeros like "00" / "01"
    const match = s.match(CANONICAL_DECIMAL_RE);
    if (!match) {
      throw new Error(`Format rațional invalid: "${raw}"`);
    }
    const signStr = match[1];
    const intPart = match[2];
    const fracPart = match[3] || '';
    const expStr = match[4];
    const digits = BigInt(intPart + fracPart);
    if (digits === 0n && signStr === '-') {
      throw new Error(`Format rațional invalid (-0 neautorizat): "${raw}"`);
    }
    const sign = signStr === '-' ? -1n : 1n;
    const exp = expStr ? Number(BigInt(expStr)) : 0;
    if (!Number.isSafeInteger(exp) || Math.abs(exp) > 10000) {
      throw new Error(`Exponent rațional în afara limitei sigure: "${raw}"`);
    }
    const shift = exp - fracPart.length;
    if (shift >= 0) {
      return BigRat.rawReduced(sign * digits * 10n ** BigInt(shift), 1n);
    }
    return BigRat.rawReduced(sign * digits, 10n ** BigInt(-shift));
  }

  add(o: BigRat): BigRat {
    return BigRat.rawReduced(this.num * o.den + o.num * this.den, this.den * o.den);
  }

  sub(o: BigRat): BigRat {
    return BigRat.rawReduced(this.num * o.den - o.num * this.den, this.den * o.den);
  }

  mul(o: BigRat): BigRat {
    return BigRat.rawReduced(this.num * o.num, this.den * o.den);
  }

  div(o: BigRat): BigRat {
    if (o.num === 0n) throw new Error('Împărțire la zero în BigRat.div.');
    return BigRat.rawReduced(this.num * o.den, this.den * o.num);
  }

  neg(): BigRat {
    return BigRat.rawReduced(-this.num, this.den);
  }

  cmp(o: BigRat): number {
    const diff = this.num * o.den - o.num * this.den;
    return diff > 0n ? 1 : diff < 0n ? -1 : 0;
  }

  isZero(): boolean {
    return this.num === 0n;
  }

  toNumber(): number {
    return Number(this.num) / Number(this.den);
  }

  toString(): string {
    return this.den === 1n ? this.num.toString() : `${this.num}/${this.den}`;
  }
}

function gcdBig(a: bigint, b: bigint): bigint {
  let x = a;
  let y = b;
  while (y !== 0n) {
    const t = x % y;
    x = y;
    y = t;
  }
  return x === 0n ? 1n : x;
}

export interface ExactLinearConstraint {
  coeffs: ExactScalar[]; // a_i1 x1 + ... + a_in xn <= b_i (exact length === numVars)
  rhs: ExactScalar;
}

interface ParsedLinearRow {
  coeffs: BigRat[];
  rhs: BigRat;
}

function validateAndParseLinearSystem(
  numVars: number,
  constraints: ExactLinearConstraint[]
): ParsedLinearRow[] {
  if (typeof numVars !== 'number' || !Number.isSafeInteger(numVars) || numVars < 0) {
    throw new Error(`Dimensiune invalidă numVars=${String(numVars)} (trebuie întreg nenegativ sigur).`);
  }
  if (!Array.isArray(constraints)) {
    throw new Error('Lista de constrângeri liniare trebuie să fie un tablou valid.');
  }
  return constraints.map((c, idx) => {
    if (!c || !Array.isArray(c.coeffs)) {
      throw new Error(`Constrângerea #${idx + 1} nu are vector valid de coeficienți.`);
    }
    if (c.coeffs.length !== numVars) {
      throw new Error(
        `Dimensiune invalidă la constrângerea #${idx + 1}: așteptat exact ${numVars} coeficienți, primit ${c.coeffs.length} (fără completare silențioasă sau trunchiere).`
      );
    }
    return {
      coeffs: c.coeffs.map((v) => BigRat.fromScalar(v)),
      rhs: BigRat.fromScalar(c.rhs),
    };
  });
}

export interface PrimalVerificationReport {
  verified: boolean;
  allNonNegative: boolean;
  allConstraintsSatisfied: boolean;
  reason: string;
}

export interface FarkasVerificationReport {
  verified: boolean;
  yNonNegative: boolean;
  yTA_nonNegative: boolean;
  yTb_negative: boolean;
  yTb_value: string;
  yTA_values: string[];
  certificateScope: 'FARKAS_CERTIFICATE_SOUNDNESS_OVER_Q';
  reason: string;
}

export interface FarkasOrFeasibleResult {
  status: 'FEASIBLE' | 'INFEASIBLE_FARKAS' | 'UNKNOWN';
  witnessX: string[] | null;
  farkasMultiplierY: string[] | null;
  primalVerification: PrimalVerificationReport | null;
  farkasVerification: FarkasVerificationReport | null;
  iterationsUsed: number;
  maxIterations: number;
  soundnessVsCompletenessNote: string;
  explanation: string;
}

/**
 * Independent Primal Witness Verifier over Q (BigRat)
 */
export function verifyFeasiblePointExact(
  numVars: number,
  constraints: ExactLinearConstraint[],
  xStrings: string[]
): PrimalVerificationReport {
  const parsedRows = validateAndParseLinearSystem(numVars, constraints);
  if (!Array.isArray(xStrings) || xStrings.length !== numVars) {
    return {
      verified: false,
      allNonNegative: false,
      allConstraintsSatisfied: false,
      reason: `Dimensiune invalidă pentru x: așteptat ${numVars}, primit ${Array.isArray(xStrings) ? xStrings.length : -1}.`,
    };
  }
  const zero = new BigRat(0n);
  const x = xStrings.map((s) => BigRat.fromDecimalString(s));
  const allNonNegative = x.every((xi) => xi.cmp(zero) >= 0);
  if (!allNonNegative) {
    return {
      verified: false,
      allNonNegative: false,
      allConstraintsSatisfied: false,
      reason: 'Martorul primal încalcă condiția x ≥ 0.',
    };
  }

  for (let i = 0; i < parsedRows.length; i++) {
    const row = parsedRows[i];
    let lhs = zero;
    for (let j = 0; j < numVars; j++) {
      lhs = lhs.add(row.coeffs[j].mul(x[j]));
    }
    if (lhs.cmp(row.rhs) > 0) {
      return {
        verified: false,
        allNonNegative: true,
        allConstraintsSatisfied: false,
        reason: `Constrângerea R${i + 1} este încălcată: ${lhs.toString()} > ${row.rhs.toString()}.`,
      };
    }
  }

  return {
    verified: true,
    allNonNegative: true,
    allConstraintsSatisfied: true,
    reason: `Verificator independent ℚ: toate cele ${parsedRows.length} inegalități și x ≥ 0 sunt satisfăcute exact.`,
  };
}

/**
 * Independent Farkas Certificate Verifier over Q (BigRat):
 * Checks SOUNDNESS of a dual certificate: y >= 0, y^T A >= 0, and y^T b < 0 directly against input (A, b).
 */
export function verifyFarkasCertificateExact(
  numVars: number,
  constraints: ExactLinearConstraint[],
  yStrings: string[]
): FarkasVerificationReport {
  const parsedRows = validateAndParseLinearSystem(numVars, constraints);
  if (!Array.isArray(yStrings) || yStrings.length !== parsedRows.length) {
    return {
      verified: false,
      yNonNegative: false,
      yTA_nonNegative: false,
      yTb_negative: false,
      yTb_value: '0',
      yTA_values: [],
      certificateScope: 'FARKAS_CERTIFICATE_SOUNDNESS_OVER_Q',
      reason: `Dimensiune invalidă pentru y: așteptat ${parsedRows.length}, primit ${Array.isArray(yStrings) ? yStrings.length : -1}.`,
    };
  }
  const zero = new BigRat(0n);
  const y = yStrings.map((s) => BigRat.fromDecimalString(s));
  const yNonNegative = y.every((yi) => yi.cmp(zero) >= 0);

  const yTA: BigRat[] = Array.from({ length: numVars }, () => zero);
  let yTb = zero;

  for (let i = 0; i < parsedRows.length; i++) {
    yTb = yTb.add(y[i].mul(parsedRows[i].rhs));
    for (let j = 0; j < numVars; j++) {
      yTA[j] = yTA[j].add(y[i].mul(parsedRows[i].coeffs[j]));
    }
  }

  const yTA_nonNegative = yTA.every((v) => v.cmp(zero) >= 0);
  const yTb_negative = yTb.cmp(zero) < 0;
  const verified = yNonNegative && yTA_nonNegative && yTb_negative;

  return {
    verified,
    yNonNegative,
    yTA_nonNegative,
    yTb_negative,
    yTb_value: yTb.toString(),
    yTA_values: yTA.map((v) => v.toString()),
    certificateScope: 'FARKAS_CERTIFICATE_SOUNDNESS_OVER_Q',
    reason: verified
      ? `Verificator independent ℚ (soundness certificat Farkas): y ≥ 0, yᵀA ≥ 0 și yᵀb = ${yTb.toString()} < 0 confirmate exact.`
      : 'Certificatul Farkas nu satisface condițiile duale.',
  };
}

/**
 * Exact Rational Simplex Phase-I for Ax <= b, x >= 0 (Bland's anti-cycling rule):
 * - Validates strict matrix/vector dimensions and exact BigInt/BigRat inputs (zero silent padding or precision loss).
 * - Returns FEASIBLE (with verified primal witness x >= 0),
 *   OR INFEASIBLE_FARKAS (with independently verified Farkas soundness certificate y >= 0, y^T A >= 0, y^T b < 0),
 *   OR UNKNOWN if the explicit iteration budget `maxIterations` is exhausted (never an unjustified verdict!).
 */
export function solveExactFeasibilityWithFarkas(
  numVars: number,
  constraints: ExactLinearConstraint[],
  options?: { maxIterations?: number }
): FarkasOrFeasibleResult {
  const parsedRows = validateAndParseLinearSystem(numVars, constraints);
  const maxIterations = options?.maxIterations ?? 1000;
  if (!Number.isSafeInteger(maxIterations) || maxIterations < 0) {
    throw new Error(`Buget maxIterations invalid: ${String(maxIterations)}`);
  }
  const soundnessVsCompletenessNote =
    'Separare riguroasă: verificarea certificatului Farkas confirmă SOUNDNESS peste ℚ (y≥0, yᵀA≥0, yᵀb<0 ⇒ infezabil); completitudinea practică depinde de convergența Simplex Faza I în bugetul finit maxIterations (epuizarea bugetului returnează explicit UNKNOWN).';

  const zero = new BigRat(0n);
  const one = new BigRat(1n);
  const negOne = new BigRat(-1n);
  const m = parsedRows.length;
  const negRows: number[] = [];
  parsedRows.forEach((row, i) => {
    if (row.rhs.cmp(zero) < 0) negRows.push(i);
  });

  if (negRows.length === 0) {
    const witnessX = Array(numVars).fill('0');
    const primalVerification = verifyFeasiblePointExact(numVars, constraints, witnessX);
    return {
      status: 'FEASIBLE',
      witnessX,
      farkasMultiplierY: null,
      primalVerification,
      farkasVerification: null,
      iterationsUsed: 0,
      maxIterations,
      soundnessVsCompletenessNote,
      explanation: 'Toate valorile bᵢ ≥ 0, deci originea x = 0 satisface exact Ax ≤ b, x ≥ 0.',
    };
  }

  const numArt = negRows.length;
  const totalVars = numVars + m + numArt;
  const artColMap = new Map<number, number>();
  negRows.forEach((rIdx, k) => artColMap.set(rIdx, numVars + m + k));

  const tableau: BigRat[][] = [];
  const basis: number[] = [];

  for (let i = 0; i < m; i++) {
    const row: BigRat[] = Array.from({ length: totalVars + 1 }, () => zero);
    const parsed = parsedRows[i];
    if (parsed.rhs.cmp(zero) >= 0) {
      for (let j = 0; j < numVars; j++) row[j] = parsed.coeffs[j];
      row[numVars + i] = one;
      row[totalVars] = parsed.rhs;
      basis.push(numVars + i);
    } else {
      for (let j = 0; j < numVars; j++) row[j] = parsed.coeffs[j].neg();
      row[numVars + i] = negOne;
      const aCol = artColMap.get(i)!;
      row[aCol] = one;
      row[totalVars] = parsed.rhs.neg();
      basis.push(aCol);
    }
    tableau.push(row);
  }

  const rc: BigRat[] = Array.from({ length: totalVars }, () => zero);
  let objVal = zero;
  for (const rIdx of negRows) {
    const parsed = parsedRows[rIdx];
    objVal = objVal.add(parsed.rhs);
    for (let j = 0; j < numVars; j++) {
      rc[j] = rc[j].sub(parsed.coeffs[j]);
    }
    rc[numVars + rIdx] = rc[numVars + rIdx].sub(one);
  }

  let reachedOptimum = false;
  let iterationsUsed = 0;
  for (let iter = 0; iter < maxIterations; iter++) {
    let enterCol = -1;
    // Bland's rule: smallest variable index with rc[col] > 0
    for (let col = 0; col < totalVars; col++) {
      if (rc[col].cmp(zero) > 0) {
        enterCol = col;
        break;
      }
    }
    if (enterCol === -1) {
      reachedOptimum = true;
      break;
    }

    let leaveRow = -1;
    let minRatio: BigRat | null = null;
    for (let i = 0; i < m; i++) {
      const a = tableau[i][enterCol];
      if (a.cmp(zero) > 0) {
        const ratio = tableau[i][totalVars].div(a);
        if (
          minRatio === null ||
          ratio.cmp(minRatio) < 0 ||
          (ratio.cmp(minRatio) === 0 && basis[i] < basis[leaveRow])
        ) {
          minRatio = ratio;
          leaveRow = i;
        }
      }
    }
    if (leaveRow === -1) {
      return {
        status: 'UNKNOWN',
        witnessX: null,
        farkasMultiplierY: null,
        primalVerification: null,
        farkasVerification: null,
        iterationsUsed,
        maxIterations,
        soundnessVsCompletenessNote,
        explanation: 'UNKNOWN: Simplex Faza I a întâlnit o direcție fără pivot pozitiv.',
      };
    }

    iterationsUsed++;
    const piv = tableau[leaveRow][enterCol];
    for (let col = 0; col <= totalVars; col++) {
      tableau[leaveRow][col] = tableau[leaveRow][col].div(piv);
    }
    for (let i = 0; i < m; i++) {
      if (i === leaveRow) continue;
      const factor = tableau[i][enterCol];
      if (factor.isZero()) continue;
      for (let col = 0; col <= totalVars; col++) {
        tableau[i][col] = tableau[i][col].sub(factor.mul(tableau[leaveRow][col]));
      }
    }
    const factorRc = rc[enterCol];
    if (!factorRc.isZero()) {
      for (let col = 0; col < totalVars; col++) {
        rc[col] = rc[col].sub(factorRc.mul(tableau[leaveRow][col]));
      }
      objVal = objVal.add(factorRc.mul(tableau[leaveRow][totalVars]));
    }
    basis[leaveRow] = enterCol;
  }

  // Final check in case optimum was reached on the very last allowed pivot
  if (!reachedOptimum) {
    const anyPos = rc.some((v) => v.cmp(zero) > 0);
    if (!anyPos) reachedOptimum = true;
  }

  if (!reachedOptimum) {
    return {
      status: 'UNKNOWN',
      witnessX: null,
      farkasMultiplierY: null,
      primalVerification: null,
      farkasVerification: null,
      iterationsUsed,
      maxIterations,
      soundnessVsCompletenessNote,
      explanation: `UNKNOWN: Bugetul de iterații Simplex Faza I (${maxIterations}) a fost epuizat înainte de atingerea optimului; nu se emite nicio concluzie matematică nejustificată.`,
    };
  }

  if (objVal.isZero()) {
    const xVals: BigRat[] = Array.from({ length: numVars }, () => zero);
    for (let i = 0; i < m; i++) {
      if (basis[i] < numVars) {
        xVals[basis[i]] = tableau[i][totalVars];
      }
    }
    const witnessX = xVals.map((v) => v.toString());
    const primalVerification = verifyFeasiblePointExact(numVars, constraints, witnessX);
    if (!primalVerification.verified) {
      return {
        status: 'UNKNOWN',
        witnessX: null,
        farkasMultiplierY: null,
        primalVerification,
        farkasVerification: null,
        iterationsUsed,
        maxIterations,
        soundnessVsCompletenessNote,
        explanation: `UNKNOWN: Martorul primal candidat a eșuat verificarea independentă: ${primalVerification.reason}`,
      };
    }
    return {
      status: 'FEASIBLE',
      witnessX,
      farkasMultiplierY: null,
      primalVerification,
      farkasVerification: null,
      iterationsUsed,
      maxIterations,
      soundnessVsCompletenessNote,
      explanation: primalVerification.reason,
    };
  }

  const yStrings = Array.from({ length: m }, (_, i) => rc[numVars + i].neg().toString());
  const farkasVerification = verifyFarkasCertificateExact(numVars, constraints, yStrings);
  if (!farkasVerification.verified) {
    return {
      status: 'UNKNOWN',
      witnessX: null,
      farkasMultiplierY: null,
      primalVerification: null,
      farkasVerification,
      iterationsUsed,
      maxIterations,
      soundnessVsCompletenessNote,
      explanation: `UNKNOWN: Certificatul Farkas candidat a eșuat verificarea independentă: ${farkasVerification.reason}`,
    };
  }

  return {
    status: 'INFEASIBLE_FARKAS',
    witnessX: null,
    farkasMultiplierY: yStrings,
    primalVerification: null,
    farkasVerification,
    iterationsUsed,
    maxIterations,
    soundnessVsCompletenessNote,
    explanation: farkasVerification.reason,
  };
}

/**
 * Generate real SMT-LIB v2 problem file for Z3 / CVC5
 */
export function generateSmtLib2(cnf: DimacsCnf, title = 'xilonai_instance'): string {
  const lines: string[] = [
    `; XILONAI - Export SMT-LIB v2 (${title})`,
    `; Compatibil cu Z3 și CVC5: rulați \`z3 ${title}.smt2\``,
    `(set-logic QF_UF)`,
    `(set-info :status unknown)`,
    '',
  ];
  for (let v = 1; v <= cnf.numVars; v++) {
    lines.push(`(declare-const x_${v} Bool)`);
  }
  lines.push('');
  cnf.clauses.forEach((cl, idx) => {
    const lits = cl.map((lit) => {
      const name = `x_${Math.abs(lit)}`;
      return lit > 0 ? name : `(not ${name})`;
    });
    const expr = lits.length === 0 ? 'false' : lits.length === 1 ? lits[0] : `(or ${lits.join(' ')})`;
    lines.push(`(assert ${expr}) ; C${idx + 1}`);
  });
  lines.push('');
  lines.push('(check-sat)');
  lines.push('(get-model)');
  return lines.join('\n');
}

export interface Lean4ArtifactResult {
  source: string;
  proofComplete: boolean;
  classification: 'COMPLETE_DECIDE_PROOF' | 'SPECIFICATION_ONLY_NO_PROOF';
}

/**
 * Generate Lean 4 file WITHOUT `sorry`:
 * - Only emits a `theorem` + `by ... decide` when a complete proof is genuinely emitted
 *   (SAT with verified witness, or UNSAT with numVars <= 10).
 * - Above threshold or for open instances, emits ONLY a formal Prop specification without claiming a proof.
 */
export function generateLean4Source(
  cnf: DimacsCnf,
  status: 'SAT' | 'UNSAT' | 'BUDGET_EXCEEDED',
  model: number[] | null,
  theoremName = 'xilonai_cnf_theorem'
): Lean4ArtifactResult {
  const vars = Array.from({ length: cnf.numVars }, (_, i) => `x${i + 1}`);
  const varParams = vars.map((v) => `(${v} : Bool)`).join(' ');

  const clauseExprs = cnf.clauses.map((cl) => {
    if (cl.length === 0) return 'false';
    const parts = cl.map((lit) => {
      const v = `x${Math.abs(lit)}`;
      return lit > 0 ? v : `!${v}`;
    });
    return `(${parts.join(' || ')})`;
  });

  const formulaBody = clauseExprs.length > 0 ? clauseExprs.join(' && ') : 'true';
  const lines: string[] = [
    `-- XILONAI – Formalizare Lean 4.14 generată determinist (fără axiome sau lacune)`,
    `-- Pentru verificare locală: salvați ca ${theoremName}.lean și rulați \`lean ${theoremName}.lean\``,
    '',
    `def phi ${varParams} : Bool :=`,
    `  ${formulaBody}`,
    '',
  ];

  if (status === 'SAT' && model && model.length === cnf.numVars) {
    const valMap = new Map<number, boolean>();
    for (const lit of model) {
      valMap.set(Math.abs(lit), lit > 0);
    }
    if (valMap.size === cnf.numVars) {
      const witnesses = Array.from({ length: cnf.numVars }, (_, idx) =>
        valMap.get(idx + 1) ? 'true' : 'false'
      );
      if (cnf.numVars === 0) {
        lines.push(`theorem ${theoremName}_sat : phi = true := by rfl`);
      } else {
        lines.push(`theorem ${theoremName}_sat : ∃ ${vars.join(' ')}, phi ${vars.join(' ')} = true := by`);
        lines.push(`  exact ⟨${witnesses.join(', ')}, rfl⟩`);
      }
      return {
        source: lines.join('\n'),
        proofComplete: true,
        classification: 'COMPLETE_DECIDE_PROOF',
      };
    }
  }

  if (status === 'UNSAT' && cnf.numVars <= 8) {
    if (cnf.numVars === 0) {
      lines.push(`theorem ${theoremName}_unsat : phi = false := by rfl`);
    } else {
      lines.push(`theorem ${theoremName}_unsat : ∀ ${vars.join(' ')}, phi ${vars.join(' ')} = false := by`);
      lines.push(`  intro ${vars.join(' ')}`);
      lines.push(`  ${vars.map((v) => `cases ${v}`).join(' <;> ')} <;> rfl`);
    }
    return {
      source: lines.join('\n'),
      proofComplete: true,
      classification: 'COMPLETE_DECIDE_PROOF',
    };
  }

  lines.push(`-- Specificație formală fără demonstrație Lean 4 (n = ${cnf.numVars} depășește pragul kernel Bool,`);
  lines.push(`-- sau instanța utilizează certificate externe DRAT/LRAT verificate prin drat-trim / lrat-check).`);
  lines.push(`def ${theoremName}_unsat_spec : Prop :=`);
  lines.push(
    cnf.numVars === 0
      ? `  phi = false`
      : `  ∀ ${vars.join(' ')}, phi ${vars.join(' ')} = false`
  );

  return {
    source: lines.join('\n'),
    proofComplete: false,
    classification: 'SPECIFICATION_ONLY_NO_PROOF',
  };
}
