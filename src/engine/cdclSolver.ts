export interface DimacsCnf {
  numVars: number;
  clauses: number[][];
  comments: string[];
  parseWarnings?: string[];
}

export interface CdclStats {
  decisions: number;
  propagations: number;
  conflicts: number;
  learnedClauses: number;
  maxDecisionLevel: number;
  elapsedMs: number;
}

export interface RupProofStep {
  type: 'add' | 'empty';
  clause: number[];
  reason: string;
}

export interface CdclResult {
  status: 'SAT' | 'UNSAT' | 'BUDGET_EXCEEDED';
  model: number[] | null; // Strictly 1..numVars, unique consistent literals
  rupProof: RupProofStep[];
  rupText: string; // Strictly RUP steps + optional 'd' deletion (NOT full RAT/DRAT)
  stats: CdclStats;
}

export interface RupVerificationResult {
  verified: boolean;
  checkedSteps: number;
  derivedEmptyClause: boolean;
  failureStep: number | null;
  reason: string;
  elapsedMs: number;
}

export interface ModelVerificationResult {
  valid: boolean;
  failingClause: number | null;
  checkedClauses: number;
  reason: string;
}

const CANONICAL_ZERO_RE = /^0$/;
const CANONICAL_NONZERO_INT_RE = /^-?[1-9]\d*$/;
const CANONICAL_NONNEG_INT_RE = /^(?:0|[1-9]\d*)$/;
const MAX_SAFE_BIG = BigInt(Number.MAX_SAFE_INTEGER);
const MIN_SAFE_BIG = BigInt(Number.MIN_SAFE_INTEGER);

export function parseStrictNonZeroSafeInt(tok: string): number | null {
  if (!CANONICAL_NONZERO_INT_RE.test(tok)) return null;
  const bi = BigInt(tok);
  if (bi < MIN_SAFE_BIG || bi > MAX_SAFE_BIG) return null;
  return Number(bi);
}

export function parseStrictNonNegSafeInt(tok: string): number | null {
  if (!CANONICAL_NONNEG_INT_RE.test(tok)) return null;
  const bi = BigInt(tok);
  if (bi < 0n || bi > MAX_SAFE_BIG) return null;
  return Number(bi);
}

export function isStrictZeroToken(tok: string): boolean {
  return CANONICAL_ZERO_RE.test(tok);
}

export function parseDimacs(text: string): DimacsCnf {
  if (typeof text !== 'string') {
    throw new Error('Intrarea DIMACS trebuie să fie un șir de caractere.');
  }
  const lines = text.split(/\r?\n/);
  const comments: string[] = [];
  const parseWarnings: string[] = [];
  let hasHeader = false;
  let declaredVars = 0;
  let declaredClauses = 0;
  const clauses: number[][] = [];
  let currentClause: number[] = [];

  for (let lineIdx = 0; lineIdx < lines.length; lineIdx++) {
    const line = lines[lineIdx].trim();
    if (!line) continue;
    if (line === 'c' || line.startsWith('c ')) {
      comments.push(line.slice(1).trim());
      continue;
    }
    if (line === 'p' || line.startsWith('p ')) {
      if (hasHeader) {
        throw new Error(`Antet DIMACS duplicat la linia ${lineIdx + 1}: "${line}"`);
      }
      const parts = line.split(/\s+/);
      if (parts.length !== 4 || parts[1] !== 'cnf') {
        throw new Error(`Antet DIMACS invalid la linia ${lineIdx + 1}: "${line}"`);
      }
      const nv = parseStrictNonNegSafeInt(parts[2]);
      const nc = parseStrictNonNegSafeInt(parts[3]);
      if (nv === null || nc === null) {
        throw new Error(`Valori numerice invalide în antetul DIMACS la linia ${lineIdx + 1}: "${line}"`);
      }
      hasHeader = true;
      declaredVars = nv;
      declaredClauses = nc;
      continue;
    }
    if (!hasHeader) {
      throw new Error(`Clauză întâlnită înaintea antetului "p cnf" la linia ${lineIdx + 1}.`);
    }
    const tokens = line.split(/\s+/);
    for (const tok of tokens) {
      if (!tok) continue;
      if (isStrictZeroToken(tok)) {
        clauses.push(currentClause);
        currentClause = [];
        continue;
      }
      const lit = parseStrictNonZeroSafeInt(tok);
      if (lit === null) {
        throw new Error(`Token/literal invalid sau în afara preciziei sigure la linia ${lineIdx + 1}: "${tok}"`);
      }
      if (Math.abs(lit) > declaredVars) {
        throw new Error(
          `Literalul ${lit} la linia ${lineIdx + 1} depășește numărul declarat de variabile (${declaredVars}).`
        );
      }
      currentClause.push(lit);
    }
  }
  if (!hasHeader) {
    throw new Error('Lipsește antetul obligatoriu "p cnf <vars> <clauses>".');
  }
  if (currentClause.length > 0) {
    throw new Error('Ultima clauză DIMACS nu este încheiată cu terminatorul explicit 0.');
  }
  if (clauses.length !== declaredClauses) {
    throw new Error(
      `Neconcordanță DIMACS: antetul declară ${declaredClauses} clauze, dar fișierul conține ${clauses.length}.`
    );
  }
  return { numVars: declaredVars, clauses, comments, parseWarnings };
}

export function formatDimacs(cnf: DimacsCnf): string {
  const headerComments = cnf.comments.map((c) => `c ${c}`);
  const header = `p cnf ${cnf.numVars} ${cnf.clauses.length}`;
  const body = cnf.clauses.map((cl) => `${cl.join(' ')} 0`);
  return [...headerComments, header, ...body].join('\n');
}

/**
 * Independent SAT Model Verifier in O(m + n):
 * Enforces strict soundness:
 * 1. Every literal must be a non-zero integer in [-numVars, numVars] \ {0}.
 * 2. No contradictory literals (e.g. [1, -1]) and no duplicate variables (e.g. [1, 1]).
 * 3. Model must be complete: every variable 1..numVars must be assigned exactly once.
 * 4. Formula must contain no empty clause, and every clause must have >= 1 true literal.
 */
export function verifySatModel(
  cnf: DimacsCnf,
  model: number[]
): ModelVerificationResult {
  if (!Array.isArray(model)) {
    return {
      valid: false,
      failingClause: null,
      checkedClauses: 0,
      reason: 'Modelul furnizat nu este o listă validă de literali.',
    };
  }

  const assignment = new Map<number, boolean>();

  for (let idx = 0; idx < model.length; idx++) {
    const lit = model[idx];
    if (typeof lit !== 'number' || !Number.isSafeInteger(lit) || lit === 0) {
      return {
        valid: false,
        failingClause: null,
        checkedClauses: 0,
        reason: `Literal invalid la poziția ${idx}: ${String(lit)} (trebuie să fie întreg nenul sigur).`,
      };
    }

    const varId = Math.abs(lit);
    if (varId > cnf.numVars) {
      return {
        valid: false,
        failingClause: null,
        checkedClauses: 0,
        reason: `Variabila x_${varId} depășește numărul declarat de variabile (${cnf.numVars}).`,
      };
    }

    const boolVal = lit > 0;
    if (assignment.has(varId)) {
      const existing = assignment.get(varId)!;
      if (existing !== boolVal) {
        return {
          valid: false,
          failingClause: null,
          checkedClauses: 0,
          reason: `Model contradictoriu: variabila x_${varId} apare atât ca ${varId} cât și ca -${varId}.`,
        };
      }
      return {
        valid: false,
        failingClause: null,
        checkedClauses: 0,
        reason: `Model invalid: variabila x_${varId} este duplicată în atribuire.`,
      };
    }

    assignment.set(varId, boolVal);
  }

  for (let v = 1; v <= cnf.numVars; v++) {
    if (!assignment.has(v)) {
      return {
        valid: false,
        failingClause: null,
        checkedClauses: 0,
        reason: `Model incomplet: lipsește atribuirea pentru variabila x_${v} (din ${cnf.numVars} variabile).`,
      };
    }
  }

  for (let i = 0; i < cnf.clauses.length; i++) {
    const cl = cnf.clauses[i];
    if (cl.length === 0) {
      return {
        valid: false,
        failingClause: i + 1,
        checkedClauses: i + 1,
        reason: `Formula conține clauza vidă la poziția #${i + 1}; nu poate fi satisfăcută.`,
      };
    }
    const sat = cl.some((lit) => {
      const v = Math.abs(lit);
      const assigned = assignment.get(v);
      return assigned !== undefined && assigned === (lit > 0);
    });
    if (!sat) {
      return {
        valid: false,
        failingClause: i + 1,
        checkedClauses: i + 1,
        reason: `Clauza #${i + 1} (${cl.join(' ')}) este falsă sub modelul furnizat.`,
      };
    }
  }

  return {
    valid: true,
    failingClause: null,
    checkedClauses: cnf.clauses.length,
    reason: `Model consistent și complet verificat pe toate cele ${cnf.clauses.length} clauze (${cnf.numVars} variabile).`,
  };
}

/**
 * Real CDCL SAT Solver with:
 * - Unit Propagation
 * - 1-UIP Conflict Analysis & Clause Learning (guaranteed RUP)
 * - Non-chronological Backjumping
 * - Activity-based variable selection (VSIDS-style decay)
 * - RUP certificate emission for UNSAT (subset RUP of DRAT; no RAT inferences)
 */
export function solveCdcl(
  cnf: DimacsCnf,
  maxConflicts = 50000
): CdclResult {
  const t0 = performance.now();

  let maxLitVar = cnf.numVars;
  for (const raw of cnf.clauses) {
    for (const lit of raw) {
      if (!Number.isInteger(lit) || lit === 0) {
        throw new Error(`Literal invalid în clauză: ${String(lit)}`);
      }
      maxLitVar = Math.max(maxLitVar, Math.abs(lit));
    }
  }
  const n = maxLitVar;

  // Immediate empty clause check BEFORE dropping tautologies
  for (let i = 0; i < cnf.clauses.length; i++) {
    if (cnf.clauses[i].length === 0) {
      return {
        status: 'UNSAT',
        model: null,
        rupProof: [{ type: 'empty', clause: [], reason: `Clauză vidă inițială la poziția #${i + 1}` }],
        rupText: '0\n',
        stats: {
          decisions: 0,
          propagations: 0,
          conflicts: 1,
          learnedClauses: 0,
          maxDecisionLevel: 0,
          elapsedMs: performance.now() - t0,
        },
      };
    }
  }

  // Deduplicate literals within each clause and drop tautologies
  const baseClauses: number[][] = [];
  for (const raw of cnf.clauses) {
    const litSet = new Set<number>();
    let tautology = false;
    for (const lit of raw) {
      if (litSet.has(-lit)) {
        tautology = true;
        break;
      }
      litSet.add(lit);
    }
    if (!tautology) {
      baseClauses.push(Array.from(litSet));
    }
  }

  const allClauses: number[][] = baseClauses.map((c) => [...c]);
  const assignment = new Int8Array(n + 1); // 0 = unassigned, 1 = true, -1 = false
  const level = new Int32Array(n + 1);
  const reasonClause = new Int32Array(n + 1).fill(-1);
  const trail: number[] = [];
  const trailLimits: number[] = [];
  const activity = new Float64Array(n + 1);

  for (const cl of allClauses) {
    for (const lit of cl) {
      activity[Math.abs(lit)] += 1.0;
    }
  }
  let bumpIncrement = 1.0;

  let decisions = 0;
  let propagations = 0;
  let conflicts = 0;
  let learnedClauses = 0;
  let maxDecisionLevel = 0;
  const rupProof: RupProofStep[] = [];

  const litValue = (lit: number): number => {
    const v = Math.abs(lit);
    const val = assignment[v];
    if (val === 0) return 0;
    return lit > 0 ? val : -val;
  };

  const assignLiteral = (lit: number, dl: number, reasonIdx: number) => {
    const v = Math.abs(lit);
    assignment[v] = lit > 0 ? 1 : -1;
    level[v] = dl;
    reasonClause[v] = reasonIdx;
    trail.push(lit);
  };

  const backtrackTo = (targetLevel: number) => {
    while (trailLimits.length > targetLevel) {
      const limit = trailLimits.pop()!;
      while (trail.length > limit) {
        const lit = trail.pop()!;
        const v = Math.abs(lit);
        assignment[v] = 0;
        level[v] = 0;
        reasonClause[v] = -1;
      }
    }
  };

  const propagate = (currentLevel: number): number => {
    let prevTrailLen = -1;
    while (prevTrailLen !== trail.length) {
      prevTrailLen = trail.length;
      for (let cIdx = 0; cIdx < allClauses.length; cIdx++) {
        const cl = allClauses[cIdx];
        let falseCount = 0;
        let unassignedLit = 0;
        let satisfied = false;

        for (let i = 0; i < cl.length; i++) {
          const val = litValue(cl[i]);
          if (val === 1) {
            satisfied = true;
            break;
          } else if (val === 0) {
            unassignedLit = cl[i];
          } else {
            falseCount++;
          }
        }

        if (satisfied) continue;
        if (falseCount === cl.length) {
          return cIdx;
        }
        if (falseCount === cl.length - 1 && unassignedLit !== 0) {
          propagations++;
          assignLiteral(unassignedLit, currentLevel, cIdx);
        }
      }
    }
    return -1;
  };

  const analyzeConflict1UIP = (
    conflictIdx: number,
    currentLevel: number
  ): { learned: number[]; backjumpLevel: number } => {
    const seen = new Uint8Array(n + 1);
    const outClause: number[] = [];
    let counter = 0;
    let p = 0;
    let clauseIdx = conflictIdx;
    let trailIdx = trail.length - 1;

    do {
      const cl = allClauses[clauseIdx];
      for (let i = 0; i < cl.length; i++) {
        const lit = cl[i];
        if (p !== 0 && lit === p) continue;
        const v = Math.abs(lit);
        if (!seen[v] && level[v] > 0) {
          seen[v] = 1;
          activity[v] += bumpIncrement;
          if (level[v] === currentLevel) {
            counter++;
          } else {
            outClause.push(lit);
          }
        }
      }

      while (trailIdx >= 0 && !seen[Math.abs(trail[trailIdx])]) {
        trailIdx--;
      }
      p = trail[trailIdx];
      clauseIdx = reasonClause[Math.abs(p)];
      seen[Math.abs(p)] = 0;
      counter--;
      trailIdx--;
    } while (counter > 0);

    const uipLit = -p;
    const learned = [uipLit, ...outClause];

    bumpIncrement *= 1.05;
    if (bumpIncrement > 1e100) {
      for (let v = 1; v <= n; v++) activity[v] *= 1e-100;
      bumpIncrement *= 1e-100;
    }

    let backjumpLevel = 0;
    for (let i = 1; i < learned.length; i++) {
      const dl = level[Math.abs(learned[i])];
      if (dl > backjumpLevel) backjumpLevel = dl;
    }

    return { learned, backjumpLevel };
  };

  let currentLevel = 0;

  while (true) {
    const conflictIdx = propagate(currentLevel);

    if (conflictIdx !== -1) {
      conflicts++;
      if (currentLevel === 0) {
        rupProof.push({
          type: 'empty',
          clause: [],
          reason: `Conflict la nivelul 0 (clauza #${conflictIdx + 1}) → derivare RUP a clauzei vide ⊥`,
        });
        const rupLines = [
          ...rupProof
            .filter((s) => s.type === 'add')
            .map((s) => `${s.clause.join(' ')} 0`),
          '0',
        ];
        return {
          status: 'UNSAT',
          model: null,
          rupProof,
          rupText: rupLines.join('\n') + '\n',
          stats: {
            decisions,
            propagations,
            conflicts,
            learnedClauses,
            maxDecisionLevel,
            elapsedMs: performance.now() - t0,
          },
        };
      }

      if (conflicts >= maxConflicts) {
        const rupLines = rupProof
          .filter((s) => s.type === 'add')
          .map((s) => `${s.clause.join(' ')} 0`);
        return {
          status: 'BUDGET_EXCEEDED',
          model: null,
          rupProof,
          rupText: rupLines.join('\n'),
          stats: {
            decisions,
            propagations,
            conflicts,
            learnedClauses,
            maxDecisionLevel,
            elapsedMs: performance.now() - t0,
          },
        };
      }

      const { learned, backjumpLevel } = analyzeConflict1UIP(conflictIdx, currentLevel);
      backtrackTo(backjumpLevel);
      currentLevel = backjumpLevel;

      const newIdx = allClauses.length;
      allClauses.push(learned);
      learnedClauses++;
      rupProof.push({
        type: 'add',
        clause: learned,
        reason: `1-UIP din conflict #${conflicts} (backjump la nivel ${backjumpLevel})`,
      });

      if (learned.length === 0) {
        const rupLines = [
          ...rupProof
            .filter((s) => s.type === 'add')
            .map((s) => `${s.clause.join(' ')} 0`),
          '0',
        ];
        return {
          status: 'UNSAT',
          model: null,
          rupProof,
          rupText: rupLines.join('\n') + '\n',
          stats: {
            decisions,
            propagations,
            conflicts,
            learnedClauses,
            maxDecisionLevel,
            elapsedMs: performance.now() - t0,
          },
        };
      }

      assignLiteral(learned[0], currentLevel, newIdx);
    } else {
      let bestVar = 0;
      let bestAct = -1;
      for (let v = 1; v <= n; v++) {
        if (assignment[v] === 0 && activity[v] > bestAct) {
          bestAct = activity[v];
          bestVar = v;
        }
      }

      if (bestVar === 0) {
        const model: number[] = [];
        for (let v = 1; v <= n; v++) {
          model.push(assignment[v] >= 0 ? v : -v);
        }
        return {
          status: 'SAT',
          model,
          rupProof: [],
          rupText: '',
          stats: {
            decisions,
            propagations,
            conflicts,
            learnedClauses,
            maxDecisionLevel,
            elapsedMs: performance.now() - t0,
          },
        };
      }

      decisions++;
      currentLevel++;
      if (currentLevel > maxDecisionLevel) maxDecisionLevel = currentLevel;
      trailLimits.push(trail.length);
      assignLiteral(-bestVar, currentLevel, -1);
    }
  }
}

function normalizeClauseForRup(raw: number[]): { tautology: boolean; lits: number[] } {
  const seen = new Set<number>();
  for (const lit of raw) {
    if (seen.has(-lit)) {
      return { tautology: true, lits: [] };
    }
    seen.add(lit);
  }
  return { tautology: false, lits: Array.from(seen) };
}

/**
 * Independent RUP Proof Verifier (Zero-Trust):
 * Checks Reverse Unit Propagation (RUP) ONLY (and optional 'd' deletion steps).
 * Does NOT support full DRAT (Resolution Asymmetric Tautology / RAT inferences) and
 * rejects malformed lines, non-0-terminated steps, or non-RUP steps.
 */
export function verifyRupCertificate(
  cnf: DimacsCnf,
  rupText: string
): RupVerificationResult {
  const t0 = performance.now();
  const activeClauses: number[][] = [];
  for (const raw of cnf.clauses) {
    const norm = normalizeClauseForRup(raw);
    if (!norm.tautology) {
      activeClauses.push(norm.lits);
    }
  }

  const lines = rupText.split(/\r?\n/);
  let checkedSteps = 0;

  const isRup = (clauses: number[][], candidate: number[]): boolean => {
    const normCand = normalizeClauseForRup(candidate);
    if (normCand.tautology) return true;

    const val = new Map<number, boolean>();
    const setLit = (lit: number): boolean => {
      const v = Math.abs(lit);
      const b = lit > 0;
      if (val.has(v)) {
        return val.get(v) === b;
      }
      val.set(v, b);
      return true;
    };

    for (const lit of normCand.lits) {
      if (!setLit(-lit)) {
        return true;
      }
    }

    let changed = true;
    while (changed) {
      changed = false;
      for (const cl of clauses) {
        if (cl.length === 0) return true;
        let sat = false;
        let unassigned = 0;
        let unassignedCount = 0;
        for (const lit of cl) {
          const v = Math.abs(lit);
          if (val.has(v)) {
            if (val.get(v) === (lit > 0)) {
              sat = true;
              break;
            }
          } else {
            unassigned = lit;
            unassignedCount++;
          }
        }
        if (sat) continue;
        if (unassignedCount === 0) {
          return true;
        }
        if (unassignedCount === 1) {
          if (!setLit(unassigned)) return true;
          changed = true;
        }
      }
    }
    return false;
  };

  let derivedEmptyClause = false;
  let stepsUntilEmpty = 0;

  for (let lineIdx = 0; lineIdx < lines.length; lineIdx++) {
    const line = lines[lineIdx].trim();
    if (!line || line === 'c' || line.startsWith('c ')) continue;

    if (line.startsWith('d ')) {
      const tokens = line.slice(2).trim().split(/\s+/);
      if (tokens.length === 0 || !isStrictZeroToken(tokens[tokens.length - 1])) {
        return {
          verified: false,
          checkedSteps,
          derivedEmptyClause: false,
          failureStep: checkedSteps + 1,
          reason: `Linie de ștergere invalidă (lipsește terminatorul strict 0) la linia ${lineIdx + 1}.`,
          elapsedMs: performance.now() - t0,
        };
      }
      const delSet = new Set<number>();
      for (let i = 0; i < tokens.length - 1; i++) {
        const lit = parseStrictNonZeroSafeInt(tokens[i]);
        if (lit === null) {
          return {
            verified: false,
            checkedSteps,
            derivedEmptyClause: false,
            failureStep: checkedSteps + 1,
            reason: `Token invalid în linia de ștergere la linia ${lineIdx + 1}: "${tokens[i]}".`,
            elapsedMs: performance.now() - t0,
          };
        }
        delSet.add(lit);
      }
      if (!derivedEmptyClause) {
        const idx = activeClauses.findIndex(
          (c) => c.length === delSet.size && c.every((l) => delSet.has(l))
        );
        if (idx !== -1) activeClauses.splice(idx, 1);
      }
      continue;
    }

    const tokens = line.split(/\s+/);
    if (!isStrictZeroToken(tokens[tokens.length - 1])) {
      return {
        verified: false,
        checkedSteps,
        derivedEmptyClause: false,
        failureStep: checkedSteps + 1,
        reason: `Pas RUP invalid la linia ${lineIdx + 1}: linia trebuie să se încheie cu terminatorul strict 0.`,
        elapsedMs: performance.now() - t0,
      };
    }

    const rawClause: number[] = [];
    for (let i = 0; i < tokens.length - 1; i++) {
      const lit = parseStrictNonZeroSafeInt(tokens[i]);
      if (lit === null) {
        return {
          verified: false,
          checkedSteps,
          derivedEmptyClause: false,
          failureStep: checkedSteps + 1,
          reason: `Literal invalid în certificatul RUP la linia ${lineIdx + 1}: "${tokens[i]}".`,
          elapsedMs: performance.now() - t0,
        };
      }
      rawClause.push(lit);
    }

    if (derivedEmptyClause) {
      // Syntax of trailing steps after empty clause is fully validated above!
      continue;
    }

    checkedSteps++;
    const norm = normalizeClauseForRup(rawClause);

    if (!isRup(activeClauses, rawClause)) {
      return {
        verified: false,
        checkedSteps,
        derivedEmptyClause: false,
        failureStep: checkedSteps,
        reason: `Pasul #${checkedSteps} (${rawClause.join(' ') || '⊥'}) nu satisface proprietatea RUP (Reverse Unit Propagation).`,
        elapsedMs: performance.now() - t0,
      };
    }

    if (rawClause.length === 0) {
      derivedEmptyClause = true;
      stepsUntilEmpty = checkedSteps;
      continue;
    }

    if (!norm.tautology) {
      activeClauses.push(norm.lits);
    }
  }

  if (derivedEmptyClause) {
    return {
      verified: true,
      checkedSteps: stepsUntilEmpty,
      derivedEmptyClause: true,
      failureStep: null,
      reason: `Certificat RUP valid: clauza vidă ⊥ a fost derivată prin RUP în ${stepsUntilEmpty} pași, iar sintaxa integrală a fișierului a fost validată.`,
      elapsedMs: performance.now() - t0,
    };
  }

  return {
    verified: false,
    checkedSteps,
    derivedEmptyClause: false,
    failureStep: null,
    reason: 'Certificatul s-a încheiat fără derivarea clauzei vide ⊥ (0).',
    elapsedMs: performance.now() - t0,
  };
}
