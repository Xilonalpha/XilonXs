import {
  isStrictZeroToken,
  parseStrictNonZeroSafeInt,
  type DimacsCnf,
} from '../engine/cdclSolver';

export interface DratVerificationResult {
  verified: boolean;
  checkedSteps: number;
  rupSteps: number;
  ratSteps: number;
  deletionSteps: number;
  derivedEmptyClause: boolean;
  failureStep: number | null;
  reason: string;
  elapsedMs: number;
}

export interface LratVerificationResult {
  verified: boolean;
  checkedSteps: number;
  rupSteps: number;
  ratSteps: number;
  deletionSteps: number;
  derivedEmptyClause: boolean;
  failureStep: number | null;
  reason: string;
  elapsedMs: number;
}

const CANONICAL_POS_INT_RE = /^[1-9]\d*$/;
const MAX_SAFE_BIG = BigInt(Number.MAX_SAFE_INTEGER);

function parseStrictPositiveSafeInt(tok: string): number | null {
  if (!CANONICAL_POS_INT_RE.test(tok)) return null;
  const bi = BigInt(tok);
  if (bi <= 0n || bi > MAX_SAFE_BIG) return null;
  return Number(bi);
}

function normalizeClause(raw: number[]): { tautology: boolean; lits: number[] } {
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
 * Checks if candidate clause C is RUP wrt activeClauses:
 * Assumes ¬C, runs unit propagation to fixpoint, succeeds iff conflict occurs.
 */
export function isClauseRup(clauses: number[][], candidate: number[]): boolean {
  const norm = normalizeClause(candidate);
  if (norm.tautology) return true;

  const val = new Map<number, boolean>();
  const setLit = (lit: number): boolean => {
    const v = Math.abs(lit);
    const b = lit > 0;
    if (val.has(v)) return val.get(v) === b;
    val.set(v, b);
    return true;
  };

  for (const lit of norm.lits) {
    if (!setLit(-lit)) return true;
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
      if (unassignedCount === 0) return true;
      if (unassignedCount === 1) {
        if (!setLit(unassigned)) return true;
        changed = true;
      }
    }
  }
  return false;
}

/**
 * Checks if candidate clause C is RAT (Resolution Asymmetric Tautology) on pivot p = C[0]:
 * For every clause D in activeClauses containing -p, the resolvent C ∪ (D \ {-p}) must be RUP wrt activeClauses.
 */
export function isClauseRat(clauses: number[][], candidate: number[]): boolean {
  const norm = normalizeClause(candidate);
  if (norm.tautology) return true;
  if (norm.lits.length === 0) return false; // empty clause cannot be RAT unless RUP

  const pivot = candidate[0]; // Standard DRAT spec: pivot is first literal in clause
  for (const d of clauses) {
    if (!d.includes(-pivot)) continue;
    const resolvent = [...norm.lits, ...d.filter((l) => l !== -pivot)];
    if (!isClauseRup(clauses, resolvent)) {
      return false;
    }
  }
  return true;
}

/**
 * Full DRAT Proof Verifier (supports RUP, RAT on pivot C[0], and 'd' clause deletions).
 */
export function verifyDratCertificate(
  cnf: DimacsCnf,
  dratText: string
): DratVerificationResult {
  const t0 = performance.now();
  const activeClauses: number[][] = [];
  for (const raw of cnf.clauses) {
    const norm = normalizeClause(raw);
    if (!norm.tautology) activeClauses.push(norm.lits);
  }

  const lines = dratText.split(/\r?\n/);
  let checkedSteps = 0;
  let rupSteps = 0;
  let ratSteps = 0;
  let deletionSteps = 0;
  let derivedEmptyClause = false;

  for (let lineIdx = 0; lineIdx < lines.length; lineIdx++) {
    const line = lines[lineIdx].trim();
    if (!line || line.startsWith('c')) continue;

    if (line.startsWith('d ')) {
      const tokens = line.slice(2).trim().split(/\s+/);
      if (tokens.length === 0 || !isStrictZeroToken(tokens[tokens.length - 1])) {
        return {
          verified: false,
          checkedSteps,
          rupSteps,
          ratSteps,
          deletionSteps,
          derivedEmptyClause: false,
          failureStep: checkedSteps + 1,
          reason: `Ștergere DRAT invalidă la linia ${lineIdx + 1}: lipsește terminatorul strict "0".`,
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
            rupSteps,
            ratSteps,
            deletionSteps,
            derivedEmptyClause: false,
            failureStep: checkedSteps + 1,
            reason: `Token invalid în ștergere DRAT la linia ${lineIdx + 1}: "${tokens[i]}".`,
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
        deletionSteps++;
      }
      continue;
    }

    const rawTokens = line.startsWith('a ') ? line.slice(2).trim().split(/\s+/) : line.split(/\s+/);
    if (rawTokens.length === 0 || !isStrictZeroToken(rawTokens[rawTokens.length - 1])) {
      return {
        verified: false,
        checkedSteps,
        rupSteps,
        ratSteps,
        deletionSteps,
        derivedEmptyClause: false,
        failureStep: checkedSteps + 1,
        reason: `Pas DRAT invalid la linia ${lineIdx + 1}: lipsește terminatorul strict "0".`,
        elapsedMs: performance.now() - t0,
      };
    }

    const rawClause: number[] = [];
    for (let i = 0; i < rawTokens.length - 1; i++) {
      const lit = parseStrictNonZeroSafeInt(rawTokens[i]);
      if (lit === null) {
        return {
          verified: false,
          checkedSteps,
          rupSteps,
          ratSteps,
          deletionSteps,
          derivedEmptyClause: false,
          failureStep: checkedSteps + 1,
          reason: `Literal invalid la linia ${lineIdx + 1}: "${rawTokens[i]}".`,
          elapsedMs: performance.now() - t0,
        };
      }
      rawClause.push(lit);
    }

    // Even after deriving the empty clause, we MUST continue validating syntax of all trailing lines!
    if (derivedEmptyClause) {
      continue;
    }

    checkedSteps++;
    if (isClauseRup(activeClauses, rawClause)) {
      rupSteps++;
    } else if (isClauseRat(activeClauses, rawClause)) {
      ratSteps++;
    } else {
      return {
        verified: false,
        checkedSteps,
        rupSteps,
        ratSteps,
        deletionSteps,
        derivedEmptyClause: false,
        failureStep: checkedSteps,
        reason: `Pasul DRAT #${checkedSteps} (${rawClause.join(' ') || '⊥'}) nu este nici RUP, nici RAT pe pivotul ${rawClause[0] ?? '⊥'}.`,
        elapsedMs: performance.now() - t0,
      };
    }

    if (rawClause.length === 0) {
      derivedEmptyClause = true;
      continue;
    }

    const norm = normalizeClause(rawClause);
    if (!norm.tautology) activeClauses.push(norm.lits);
  }

  if (derivedEmptyClause) {
    return {
      verified: true,
      checkedSteps,
      rupSteps,
      ratSteps,
      deletionSteps,
      derivedEmptyClause: true,
      failureStep: null,
      reason: `Certificat DRAT valid (${rupSteps} pași RUP, ${ratSteps} pași RAT, ${deletionSteps} ștergeri, sintaxă complet verificată integral).`,
      elapsedMs: performance.now() - t0,
    };
  }

  return {
    verified: false,
    checkedSteps,
    rupSteps,
    ratSteps,
    deletionSteps,
    derivedEmptyClause: false,
    failureStep: null,
    reason: 'Certificatul DRAT s-a încheiat fără derivarea clauzei vide ⊥.',
    elapsedMs: performance.now() - t0,
  };
}

/**
 * Full LRAT Proof Verifier (Linear RAT with explicit clause IDs & propagation hints):
 * Syntax:
 *   <id> <lit_1> ... <lit_k> 0 <hint_1> ... <hint_r> 0
 *   <id> d <del_id_1> ... <del_id_k> 0
 * Negative hint IDs mark RAT resolution candidate clause IDs (-D_id followed by RUP hints for C ∪ (D\{-p})).
 */
export function verifyLratCertificate(
  cnf: DimacsCnf,
  lratText: string
): LratVerificationResult {
  const t0 = performance.now();
  const clauseMap = new Map<number, number[]>();
  cnf.clauses.forEach((raw, i) => {
    const norm = normalizeClause(raw);
    if (!norm.tautology) {
      clauseMap.set(i + 1, norm.lits);
    } else {
      // Keep original tautology slot in map for ID indexing consistency
      clauseMap.set(i + 1, raw);
    }
  });

  const checkRupWithHints = (candidate: number[], hints: number[]): boolean => {
    const norm = normalizeClause(candidate);
    if (norm.tautology) return true;
    const val = new Map<number, boolean>();
    for (const lit of norm.lits) {
      const v = Math.abs(lit);
      const b = lit < 0;
      if (val.has(v)) {
        if (val.get(v) !== b) return true;
      } else {
        val.set(v, b);
      }
    }

    for (const hid of hints) {
      const cl = clauseMap.get(hid);
      if (!cl) return false;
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
      if (unassignedCount === 0) return true; // Conflict derived strictly by hints!
      if (unassignedCount === 1) {
        val.set(Math.abs(unassigned), unassigned > 0);
      } else {
        return false; // Hint clause was not unit under current trail
      }
    }
    return false;
  };

  const usedClauseIds = new Set<number>();
  for (let i = 1; i <= cnf.clauses.length; i++) usedClauseIds.add(i);

  const lines = lratText.split(/\r?\n/);
  let checkedSteps = 0;
  let rupSteps = 0;
  let ratSteps = 0;
  let deletionSteps = 0;
  let derivedEmptyClause = false;
  let stepsUntilEmpty = 0;

  for (let lineIdx = 0; lineIdx < lines.length; lineIdx++) {
    const line = lines[lineIdx].trim();
    if (!line || line === 'c' || line.startsWith('c ')) continue;

    const tokens = line.split(/\s+/);
    const stepId = tokens.length >= 3 ? parseStrictPositiveSafeInt(tokens[0]) : null;
    if (stepId === null) {
      return {
        verified: false,
        checkedSteps,
        rupSteps,
        ratSteps,
        deletionSteps,
        derivedEmptyClause: false,
        failureStep: checkedSteps + 1,
        reason: `Linie sau ID LRAT invalid la linia ${lineIdx + 1}: "${tokens[0] ?? ''}".`,
        elapsedMs: performance.now() - t0,
      };
    }

    if (tokens[1] === 'd') {
      if (!isStrictZeroToken(tokens[tokens.length - 1])) {
        return {
          verified: false,
          checkedSteps,
          rupSteps,
          ratSteps,
          deletionSteps,
          derivedEmptyClause: false,
          failureStep: checkedSteps + 1,
          reason: `Ștergere LRAT fără terminator strict 0 la linia ${lineIdx + 1}.`,
          elapsedMs: performance.now() - t0,
        };
      }
      for (let i = 2; i < tokens.length - 1; i++) {
        const delId = parseStrictPositiveSafeInt(tokens[i]);
        if (delId === null) {
          return {
            verified: false,
            checkedSteps,
            rupSteps,
            ratSteps,
            deletionSteps,
            derivedEmptyClause: false,
            failureStep: checkedSteps + 1,
            reason: `ID de ștergere LRAT invalid la linia ${lineIdx + 1}: "${tokens[i]}".`,
            elapsedMs: performance.now() - t0,
          };
        }
        if (!derivedEmptyClause) {
          clauseMap.delete(delId);
        }
      }
      if (!derivedEmptyClause) {
        deletionSteps++;
      }
      continue;
    }

    // Strict LRAT clause ID uniqueness (cannot reuse initial CNF IDs or any previously added ID)
    if (usedClauseIds.has(stepId)) {
      return {
        verified: false,
        checkedSteps,
        rupSteps,
        ratSteps,
        deletionSteps,
        derivedEmptyClause: false,
        failureStep: checkedSteps + 1,
        reason: `ID LRAT duplicat sau deja utilizat la linia ${lineIdx + 1}: #${stepId}.`,
        elapsedMs: performance.now() - t0,
      };
    }
    usedClauseIds.add(stepId);

    // Parse clause literals up to first strict '0', then hints up to second strict '0'
    let firstZero = -1;
    for (let i = 1; i < tokens.length; i++) {
      if (isStrictZeroToken(tokens[i])) {
        firstZero = i;
        break;
      }
    }
    let secondZero = -1;
    if (firstZero !== -1) {
      for (let i = firstZero + 1; i < tokens.length; i++) {
        if (isStrictZeroToken(tokens[i])) {
          secondZero = i;
          break;
        }
      }
    }
    if (firstZero === -1 || secondZero !== tokens.length - 1) {
      return {
        verified: false,
        checkedSteps,
        rupSteps,
        ratSteps,
        deletionSteps,
        derivedEmptyClause: false,
        failureStep: checkedSteps + 1,
        reason: `Format LRAT invalid la linia ${lineIdx + 1}: necesită exact doi terminatori strict 0.`,
        elapsedMs: performance.now() - t0,
      };
    }

    const clause: number[] = [];
    for (let i = 1; i < firstZero; i++) {
      const lit = parseStrictNonZeroSafeInt(tokens[i]);
      if (lit === null) {
        return {
          verified: false,
          checkedSteps,
          rupSteps,
          ratSteps,
          deletionSteps,
          derivedEmptyClause: false,
          failureStep: checkedSteps + 1,
          reason: `Literal invalid în LRAT la linia ${lineIdx + 1}: "${tokens[i]}".`,
          elapsedMs: performance.now() - t0,
        };
      }
      clause.push(lit);
    }

    const hints: number[] = [];
    for (let i = firstZero + 1; i < secondZero; i++) {
      const hid = parseStrictNonZeroSafeInt(tokens[i]);
      if (hid === null) {
        return {
          verified: false,
          checkedSteps,
          rupSteps,
          ratSteps,
          deletionSteps,
          derivedEmptyClause: false,
          failureStep: checkedSteps + 1,
          reason: `Hint ID invalid în LRAT la linia ${lineIdx + 1}: "${tokens[i]}".`,
          elapsedMs: performance.now() - t0,
        };
      }
      hints.push(hid);
    }

    if (derivedEmptyClause) {
      // Remaining LRAT lines after empty clause still undergo full syntactic and ID-uniqueness checks above!
      continue;
    }

    checkedSteps++;
    const hasNegativeHint = hints.some((h) => h < 0);

    if (!hasNegativeHint) {
      if (hints.length === 0 && clause.length > 0) {
        // Either a tautology OR a vacuous RAT step where -clause[0] occurs in zero active clauses
        const isTaut = checkRupWithHints(clause, []);
        if (isTaut) {
          rupSteps++;
        } else {
          const pivot = clause[0];
          let hasNegPivot = false;
          for (const d of clauseMap.values()) {
            if (d.includes(-pivot)) {
              hasNegPivot = true;
              break;
            }
          }
          if (!hasNegPivot) {
            ratSteps++;
          } else {
            return {
              verified: false,
              checkedSteps,
              rupSteps,
              ratSteps,
              deletionSteps,
              derivedEmptyClause: false,
              failureStep: checkedSteps,
              reason: `Pasul LRAT #${stepId} are hint-uri goale, dar ${-pivot} apare în clauze active.`,
              elapsedMs: performance.now() - t0,
            };
          }
        }
      } else if (!checkRupWithHints(clause, hints)) {
        return {
          verified: false,
          checkedSteps,
          rupSteps,
          ratSteps,
          deletionSteps,
          derivedEmptyClause: false,
          failureStep: checkedSteps,
          reason: `Pasul LRAT #${stepId} nu a produs conflict prin hint-urile [${hints.join(', ')}].`,
          elapsedMs: performance.now() - t0,
        };
      } else {
        rupSteps++;
      }
    } else {
      // RAT check with explicit negative candidate IDs: -D_id followed by RUP hints
      if (clause.length === 0) {
        return {
          verified: false,
          checkedSteps,
          rupSteps,
          ratSteps,
          deletionSteps,
          derivedEmptyClause: false,
          failureStep: checkedSteps,
          reason: `Clauza vidă nu poate folosi RAT la pasul LRAT #${stepId}.`,
          elapsedMs: performance.now() - t0,
        };
      }
      const pivot = clause[0];
      const blocks = new Map<number, number[]>();
      let currentNegId: number | null = null;
      for (const h of hints) {
        if (h < 0) {
          currentNegId = -h;
          blocks.set(currentNegId, []);
        } else if (currentNegId !== null) {
          blocks.get(currentNegId)!.push(h);
        } else {
          return {
            verified: false,
            checkedSteps,
            rupSteps,
            ratSteps,
            deletionSteps,
            derivedEmptyClause: false,
            failureStep: checkedSteps,
            reason: `Hint pozitiv înaintea blocului RAT la pasul LRAT #${stepId}.`,
            elapsedMs: performance.now() - t0,
          };
        }
      }

      // Every active clause containing -pivot must be covered and RUP-verified
      for (const [cid, d] of clauseMap.entries()) {
        if (!d.includes(-pivot)) continue;
        const subHints = blocks.get(cid);
        if (!subHints) {
          return {
            verified: false,
            checkedSteps,
            rupSteps,
            ratSteps,
            deletionSteps,
            derivedEmptyClause: false,
            failureStep: checkedSteps,
            reason: `Pasul RAT LRAT #${stepId} omite clauza activă #${cid} conținând ${-pivot}.`,
            elapsedMs: performance.now() - t0,
          };
        }
        const resolvent = [...clause, ...d.filter((l) => l !== -pivot)];
        if (!checkRupWithHints(resolvent, subHints)) {
          return {
            verified: false,
            checkedSteps,
            rupSteps,
            ratSteps,
            deletionSteps,
            derivedEmptyClause: false,
            failureStep: checkedSteps,
            reason: `Resolventul RAT LRAT #${stepId} cu clauza #${cid} a eșuat verificarea hint-urilor.`,
            elapsedMs: performance.now() - t0,
          };
        }
      }
      ratSteps++;
    }

    if (clause.length === 0) {
      derivedEmptyClause = true;
      stepsUntilEmpty = checkedSteps;
      continue;
    }

    const norm = normalizeClause(clause);
    if (!norm.tautology) {
      clauseMap.set(stepId, norm.lits);
    }
  }

  if (derivedEmptyClause) {
    return {
      verified: true,
      checkedSteps: stepsUntilEmpty,
      rupSteps,
      ratSteps,
      deletionSteps,
      derivedEmptyClause: true,
      failureStep: null,
      reason: `Certificat LRAT valid verificat liniar (${rupSteps} RUP, ${ratSteps} RAT, ${deletionSteps} ștergeri; ID-uri unice și sintaxă integrală validate).`,
      elapsedMs: performance.now() - t0,
    };
  }

  return {
    verified: false,
    checkedSteps,
    rupSteps,
    ratSteps,
    deletionSteps,
    derivedEmptyClause: false,
    failureStep: null,
    reason: 'Certificatul LRAT s-a încheiat fără derivarea clauzei vide ⊥.',
    elapsedMs: performance.now() - t0,
  };
}

/**
 * Converts a verified RUP/DRAT proof into an explicit LRAT certificate by recording
 * the exact ordered unit-propagation hint IDs needed at each step.
 * (For RAT steps in DRAT, emits negative clause IDs + resolvent hints!)
 */
export function convertDratToLrat(cnf: DimacsCnf, dratText: string): string {
  const clauseList: Array<{ id: number; lits: number[] }> = [];
  let nextId = cnf.clauses.length + 1;
  cnf.clauses.forEach((raw, idx) => {
    const norm = normalizeClause(raw);
    if (!norm.tautology) {
      clauseList.push({ id: idx + 1, lits: norm.lits });
    }
  });

  const findRupHints = (candidate: number[]): number[] | null => {
    const norm = normalizeClause(candidate);
    if (norm.tautology) return [];
    const val = new Map<number, boolean>();
    for (const lit of norm.lits) {
      const v = Math.abs(lit);
      const b = lit < 0;
      if (val.has(v)) {
        if (val.get(v) !== b) return [];
      } else {
        val.set(v, b);
      }
    }

    const usedHints: number[] = [];
    let changed = true;
    while (changed) {
      changed = false;
      for (const entry of clauseList) {
        let sat = false;
        let unassigned = 0;
        let unassignedCount = 0;
        for (const lit of entry.lits) {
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
          usedHints.push(entry.id);
          return usedHints;
        }
        if (unassignedCount === 1) {
          usedHints.push(entry.id);
          val.set(Math.abs(unassigned), unassigned > 0);
          changed = true;
        }
      }
    }
    return null;
  };

  const outLines: string[] = [];
  for (const rawLine of dratText.split(/\r?\n/)) {
    const line = rawLine.trim();
    if (!line || line.startsWith('c')) continue;
    if (line.startsWith('d ')) {
      const toks = line.slice(2).trim().split(/\s+/);
      const delLits = toks.slice(0, -1).map(Number);
      const delSet = new Set(delLits);
      const idx = clauseList.findIndex(
        (e) => e.lits.length === delSet.size && e.lits.every((l) => delSet.has(l))
      );
      if (idx !== -1) {
        const delId = clauseList[idx].id;
        clauseList.splice(idx, 1);
        outLines.push(`${nextId++} d ${delId} 0`);
      }
      continue;
    }

    const rawToks = line.startsWith('a ') ? line.slice(2).trim().split(/\s+/) : line.split(/\s+/);
    const clause = rawToks.slice(0, -1).map(Number);
    const stepId = nextId++;

    const rupHints = findRupHints(clause);
    if (rupHints !== null) {
      const litsStr = clause.length > 0 ? `${clause.join(' ')} 0` : '0';
      const hintsStr = rupHints.length > 0 ? `${rupHints.join(' ')} 0` : '0';
      outLines.push(`${stepId} ${litsStr} ${hintsStr}`);
    } else if (clause.length > 0) {
      // Try RAT on pivot clause[0]
      const pivot = clause[0];
      const ratHints: number[] = [];
      let ok = true;
      for (const entry of clauseList) {
        if (!entry.lits.includes(-pivot)) continue;
        const resolvent = [...clause, ...entry.lits.filter((l) => l !== -pivot)];
        const subHints = findRupHints(resolvent);
        if (subHints === null) {
          ok = false;
          break;
        }
        ratHints.push(-entry.id, ...subHints);
      }
      if (!ok) {
        throw new Error(`Nu s-a putut converti pasul DRAT (${clause.join(' ')}) la LRAT.`);
      }
      outLines.push(`${stepId} ${clause.join(' ')} 0 ${ratHints.join(' ')} 0`);
    } else {
      throw new Error('Clauza vidă nu este derivabilă prin RUP.');
    }

    const norm = normalizeClause(clause);
    if (!norm.tautology) {
      clauseList.push({ id: stepId, lits: norm.lits });
    }
    if (clause.length === 0) break;
  }

  return outLines.join('\n') + '\n';
}

/**
 * Constructive Polynomial-Size Θ(n^4) DRAT Proof Generator for PHP_n^{n+1}:
 * Uses Cook's (1976) / Extended-Resolution variable-extension compression (valid RAT in DRAT)
 * to reduce PHP_n^{n+1} -> PHP_{n-1}^n recursively using auxiliary variables:
 *   e_{p,h} <-> x_{p,h} OR (x_{p,n} AND x_{n+1,h})
 *
 * Exact step-count complexity (audited & verified in Etapa 9):
 *   For each layer m = n down to 2:
 *     - Extension RAT definitions: 4 * m * (m - 1) clauses
 *     - At-most-one RUP bridge + pair clauses: 2 * (m - 1) * C(m, 2) = m * (m - 1)^2 clauses
 *     - Pigeon clauses: m clauses
 *   Plus 1 final empty clause `0`:
 *     T(n) = 1 + sum_{m=2}^n (m^3 + 2m^2 - 2m) = (1/4)n^4 + (7/6)n^3 + (1/4)n^2 - (2/3)n = Θ(n^4).
 *   Extension variables used: sum_{m=2}^n m(m-1) = (n^3 - n) / 3 = Θ(n^3).
 */
export function generateConstructivePhpDrat(nHoles: number): {
  dratText: string;
  extensionVarsUsed: number;
  totalSteps: number;
  asymptoticStepComplexity: 'Theta(n^4)';
  asymptoticExtensionVarComplexity: 'Theta(n^3)';
  exactStepCountFormula: number;
} {
  if (!Number.isSafeInteger(nHoles) || nHoles < 1) {
    throw new Error(`nHoles invalid pentru PHP DRAT: ${String(nHoles)} (trebuie întreg >= 1).`);
  }
  // Base variables: p in [0..n], h in [0..n-1] => varId = p * n + h + 1
  let nextVar = (nHoles + 1) * nHoles + 1;
  const lines: string[] = [];

  // Current layer variable grid: grid[p][h] for p=0..m, h=0..m-1
  let grid: number[][] = [];
  for (let p = 0; p < nHoles + 1; p++) {
    const row: number[] = [];
    for (let h = 0; h < nHoles; h++) {
      row.push(p * nHoles + h + 1);
    }
    grid.push(row);
  }

  // Recursive reduction from m holes down to 1 hole:
  for (let m = nHoles; m >= 2; m--) {
    const nextGrid: number[][] = [];
    // Introduce e_{p,h} <-> x_{p,h} OR (x_{p,m-1} AND x_{m,h}) for p in 0..m-1, h in 0..m-2
    for (let p = 0; p < m; p++) {
      const row: number[] = [];
      for (let h = 0; h < m - 1; h++) {
        const e = nextVar++;
        row.push(e);
        const x_ph = grid[p][h];
        const x_pm = grid[p][m - 1];
        const x_mh = grid[m][h];

        // 4 RAT clauses defining e <-> (x_ph OR (x_pm AND x_mh))
        lines.push(`${e} ${-x_ph} 0`);
        lines.push(`${e} ${-x_pm} ${-x_mh} 0`);
        lines.push(`${-e} ${x_ph} ${x_pm} 0`);
        lines.push(`${-e} ${x_ph} ${x_mh} 0`);
      }
      nextGrid.push(row);
    }

    // A) At-most-one pigeon per hole h in 0..m-2: m * (m - 1)^2 clauses per layer => Θ(n^4) total
    for (let h = 0; h < m - 1; h++) {
      for (let p1 = 0; p1 < m; p1++) {
        for (let p2 = p1 + 1; p2 < m; p2++) {
          lines.push(`${-nextGrid[p1][h]} ${-nextGrid[p2][h]} ${grid[p1][h]} 0`);
          lines.push(`${-nextGrid[p1][h]} ${-nextGrid[p2][h]} 0`);
        }
      }
    }

    // B) Pigeon p has a hole in 0..m-2: m clauses per layer
    for (let p = 0; p < m; p++) {
      const pigeonClause = nextGrid[p];
      lines.push(`${pigeonClause.join(' ')} 0`);
    }

    grid = nextGrid;
  }

  // At m = 1: unit propagation yields empty clause 0
  lines.push('0');

  // Exact closed form: (3n^4 + 14n^3 + 3n^2 - 8n) / 12
  const exactStepCountFormula =
    (3 * nHoles ** 4 + 14 * nHoles ** 3 + 3 * nHoles ** 2 - 8 * nHoles) / 12;

  return {
    dratText: lines.join('\n') + '\n',
    extensionVarsUsed: nextVar - ((nHoles + 1) * nHoles + 1),
    totalSteps: lines.length,
    asymptoticStepComplexity: 'Theta(n^4)',
    asymptoticExtensionVarComplexity: 'Theta(n^3)',
    exactStepCountFormula,
  };
}
