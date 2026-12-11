import fs from 'fs';
import path from 'path';
import crypto from 'crypto';
import { solveCdcl, verifyRupCertificate, verifySatModel, type DimacsCnf } from '../engine/cdclSolver';
import type { IncrementalProofTree, ProofTreeNode } from './types';

const SESSIONS_DIR = path.resolve(process.cwd(), 'research_archive', 'incremental_sessions');

function ensureSessionsDir() {
  if (!fs.existsSync(SESSIONS_DIR)) {
    fs.mkdirSync(SESSIONS_DIR, { recursive: true });
  }
}

function hashCnf(cnf: DimacsCnf): string {
  const canonical = `${cnf.numVars}:${cnf.clauses.map((c) => c.join(',')).join(';')}`;
  return crypto.createHash('sha256').update(canonical, 'utf-8').digest('hex');
}

/**
 * Incremental Proof Tree Engine:
 * Decomposes a CNF formula via guided literal splitting into an explicit proof tree.
 * Each branch is solved under a conflict budget:
 * - Certified UNSAT branches store their learned clauses and RUP lemmas and are NEVER re-solved on resume.
 * - Unresolved branches remain in `openQueue` and are persisted to disk so execution can pause and resume cleanly.
 */
export function createIncrementalSession(
  cnf: DimacsCnf,
  sessionId?: string
): IncrementalProofTree {
  ensureSessionsDir();
  const id = sessionId || `inc_${Date.now()}`;
  const rootId = 'node_root';
  const tree: IncrementalProofTree = {
    sessionId: id,
    problemHash: hashCnf(cnf),
    numVars: cnf.numVars,
    numBaseClauses: cnf.clauses.length,
    status: 'IN_PROGRESS',
    model: null,
    totalConflicts: 0,
    reusedCertifiedBranches: 0,
    nodes: {
      [rootId]: {
        nodeId: rootId,
        parentId: null,
        decisionLiteral: null,
        decisionLevel: 0,
        status: 'OPEN',
        learnedClausesCount: 0,
        rupSteps: [],
        childrenIds: [],
      },
    },
    rootId,
    openQueue: [rootId],
    globalLearnedClauses: [],
    globalRupSteps: [],
    updatedAt: new Date().toISOString(),
  };

  saveIncrementalSession(tree);
  return tree;
}

export function saveIncrementalSession(tree: IncrementalProofTree) {
  ensureSessionsDir();
  tree.updatedAt = new Date().toISOString();
  fs.writeFileSync(
    path.join(SESSIONS_DIR, `${tree.sessionId}.json`),
    JSON.stringify(tree, null, 2),
    'utf-8'
  );
}

export function loadIncrementalSession(sessionId: string): IncrementalProofTree {
  const filePath = path.join(SESSIONS_DIR, `${sessionId}.json`);
  if (!fs.existsSync(filePath)) {
    throw new Error(`Sesiunea incrementală "${sessionId}" nu există.`);
  }
  return JSON.parse(fs.readFileSync(filePath, 'utf-8')) as IncrementalProofTree;
}

function collectBranchAssumptions(tree: IncrementalProofTree, nodeId: string): number[] {
  const lits: number[] = [];
  let cur: ProofTreeNode | undefined = tree.nodes[nodeId];
  while (cur) {
    if (cur.decisionLiteral !== null) lits.push(cur.decisionLiteral);
    cur = cur.parentId ? tree.nodes[cur.parentId] : undefined;
  }
  return lits.reverse();
}

function pickBranchVariable(cnf: DimacsCnf, assumptions: number[]): number | null {
  const assigned = new Set(assumptions.map((l) => Math.abs(l)));
  const freq = new Map<number, number>();
  for (const cl of cnf.clauses) {
    for (const lit of cl) {
      const v = Math.abs(lit);
      if (!assigned.has(v)) {
        freq.set(v, (freq.get(v) || 0) + 1);
      }
    }
  }
  let bestVar: number | null = null;
  let bestScore = -1;
  for (const [v, sc] of freq.entries()) {
    if (sc > bestScore) {
      bestScore = sc;
      bestVar = v;
    }
  }
  if (bestVar === null) {
    for (let v = 1; v <= cnf.numVars; v++) {
      if (!assigned.has(v)) return v;
    }
  }
  return bestVar;
}

/**
 * Advances an incremental proof session by processing at most `maxNodesToProcess` open branches
 * with `conflictBudgetPerNode` CDCL conflicts each.
 * Reuses all previously certified UNSAT branches and global learned clauses; if a node hits budget,
 * splits it into two child sub-branches (v, -v) in the proof tree!
 */
export function stepIncrementalSession(
  cnf: DimacsCnf,
  tree: IncrementalProofTree,
  options: { maxNodesToProcess?: number; conflictBudgetPerNode?: number } = {}
): IncrementalProofTree {
  if (tree.status !== 'IN_PROGRESS') {
    return tree;
  }

  const maxNodes = options.maxNodesToProcess ?? 2;
  const budgetPerNode = options.conflictBudgetPerNode ?? 15;
  let processed = 0;

  // Count certified branches already present before resuming
  const existingCertified = Object.values(tree.nodes).filter(
    (n) => n.status === 'CERTIFIED_UNSAT'
  ).length;
  if (existingCertified > 0) {
    tree.reusedCertifiedBranches = existingCertified;
  }

  while (tree.openQueue.length > 0 && processed < maxNodes) {
    const nodeId = tree.openQueue.shift()!;
    const node = tree.nodes[nodeId];
    if (!node || node.status === 'CERTIFIED_UNSAT') continue;

    processed++;
    const assumptions = collectBranchAssumptions(tree, nodeId);
    const branchClauses: number[][] = [
      ...cnf.clauses,
      ...tree.globalLearnedClauses,
      ...assumptions.map((lit) => [lit]),
    ];
    const branchCnf: DimacsCnf = {
      numVars: cnf.numVars,
      clauses: branchClauses,
      comments: [],
      parseWarnings: [],
    };

    const res = solveCdcl(branchCnf, budgetPerNode);
    tree.totalConflicts += res.stats.conflicts;

    if (res.status === 'SAT' && res.model) {
      const mv = verifySatModel(cnf, res.model);
      if (mv.valid) {
        node.status = 'SAT_FOUND';
        tree.status = 'SAT';
        tree.model = res.model;
        tree.openQueue = [];
        saveIncrementalSession(tree);
        return tree;
      }
    }

    if (res.status === 'UNSAT') {
      // Branch is certified UNSAT under `assumptions`!
      // By proof-lifting: every local RUP step C under (F ∧ a_1 ∧ ... ∧ a_k) lifts to a globally valid RUP step (C ∨ ¬a_1 ∨ ... ∨ ¬a_k) under F!
      const refutationClause = assumptions.map((a) => -a);
      const localSteps = res.rupProof
        .filter((s) => s.type === 'add')
        .map((s) => s.clause);

      // Verify branch certificate independently before marking CERTIFIED_UNSAT
      const rupCheck = verifyRupCertificate(branchCnf, res.rupText);
      if (!rupCheck.verified) {
        throw new Error(`Eroare internă la certificarea ramurii ${nodeId}: ${rupCheck.reason}`);
      }

      const liftedLines: string[] = [];
      for (const localCl of localSteps) {
        const merged = Array.from(new Set([...localCl, ...refutationClause]));
        const isTaut = merged.some((l) => merged.includes(-l));
        if (!isTaut && merged.length > 0) {
          liftedLines.push(`${merged.join(' ')} 0`);
        }
      }
      const refLine = refutationClause.length > 0 ? `${refutationClause.join(' ')} 0` : '0';
      if (!liftedLines.includes(refLine)) {
        liftedLines.push(refLine);
      }

      node.status = 'CERTIFIED_UNSAT';
      node.learnedClausesCount = localSteps.length;
      node.rupSteps = liftedLines;

      if (refutationClause.length > 0) {
        tree.globalLearnedClauses.push(refutationClause);
      }
      for (const line of liftedLines) {
        if (!tree.globalRupSteps.includes(line)) {
          tree.globalRupSteps.push(line);
        }
      }
    } else {
      // Budget exceeded on this node -> split on a branching variable and push 2 open child nodes
      const splitVar = pickBranchVariable(cnf, assumptions);
      if (splitVar === null) {
        throw new Error(`Nu mai există variabile de ramificare pentru nodul ${nodeId}.`);
      }
      const leftId = `${nodeId}_L${splitVar}`;
      const rightId = `${nodeId}_R${splitVar}`;
      tree.nodes[leftId] = {
        nodeId: leftId,
        parentId: nodeId,
        decisionLiteral: splitVar,
        decisionLevel: node.decisionLevel + 1,
        status: 'OPEN',
        learnedClausesCount: 0,
        rupSteps: [],
        childrenIds: [],
      };
      tree.nodes[rightId] = {
        nodeId: rightId,
        parentId: nodeId,
        decisionLiteral: -splitVar,
        decisionLevel: node.decisionLevel + 1,
        status: 'OPEN',
        learnedClausesCount: 0,
        rupSteps: [],
        childrenIds: [],
      };
      node.childrenIds = [leftId, rightId];
      // Depth-first or breadth-first resumption of unresolved branches
      tree.openQueue.unshift(rightId, leftId);
    }
  }

  // Check if all branches are now closed (empty openQueue and status !== 'SAT')
  if (tree.openQueue.length === 0 && tree.status === 'IN_PROGRESS') {
    // Emit final empty clause derivation by propagating certified branch refutations bottom-up
    const finalizeSteps = [...tree.globalRupSteps];
    if (!finalizeSteps.includes('0')) {
      // Bottom-up RUP derivation from split nodes
      const emitInternalRup = (nid: string) => {
        const n = tree.nodes[nid];
        if (!n) return;
        for (const cid of n.childrenIds) emitInternalRup(cid);
        if (n.childrenIds.length > 0) {
          const assumptions = collectBranchAssumptions(tree, nid);
          const lemma = assumptions.map((a) => -a);
          const line = lemma.length > 0 ? `${lemma.join(' ')} 0` : '0';
          if (!finalizeSteps.includes(line)) finalizeSteps.push(line);
        }
      };
      emitInternalRup(tree.rootId);
      if (!finalizeSteps.includes('0')) finalizeSteps.push('0');
    }
    tree.globalRupSteps = finalizeSteps;

    // Final independent RUP check of the combined incremental certificate!
    const combinedProof = finalizeSteps.join('\n') + '\n';
    const finalCheck = verifyRupCertificate(cnf, combinedProof);
    if (finalCheck.verified) {
      tree.status = 'UNSAT';
    } else {
      throw new Error(`Asamblarea dovezii incrementale a eșuat verificarea RUP: ${finalCheck.reason}`);
    }
  }

  saveIncrementalSession(tree);
  return tree;
}
