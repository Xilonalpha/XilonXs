/**
 * XILONAI – Unified Mathematical Research Core Format (v2)
 * Independent of UI; canonical-ID & SHA-256 integrity-verified;
 * Prepared for direct integration with XILON PROOF ENGINE (Knuth–Stolarsky research pipeline).
 */

export type ProblemDomainKind =
  | 'CNF_DIMACS'
  | 'LINEAR_Q'
  | 'POLYNOMIAL_F2'
  | 'POLYNOMIAL_Q'
  | 'GRAPH_COMBINATORIAL'
  | 'ADDITION_CHAIN';

export interface GraphArtifact {
  canonicalId: string;
  sha256: string;
  numVertices: number;
  edges: Array<[number, number]>;
  directed?: boolean;
  wlInvariant?: string;
  metadata?: Record<string, string | number | boolean>;
}

import type { EpistemicStatus } from './epistemicStatus';

export type SymbolicExpressionNode =
  | { op: 'CONST'; value: string }
  | { op: 'VAR'; name: string }
  | { op: 'ADD' | 'MUL' | 'SUB' | 'POW'; args: SymbolicExpressionNode[] }
  | { op: 'BINOMIAL'; n: SymbolicExpressionNode; k: SymbolicExpressionNode }
  | { op: 'HAMMING_WEIGHT' | 'HAMMING'; arg: SymbolicExpressionNode }
  | { op: 'CARRIES'; left: SymbolicExpressionNode; right: SymbolicExpressionNode }
  | { op: 'CHAIN_LEN'; arg: SymbolicExpressionNode };

export interface SymbolicExpressionArtifact {
  canonicalId: string;
  sha256: string;
  pretty: string;
  ast: SymbolicExpressionNode;
}

export interface ProblemSpec {
  id: string;
  canonicalId?: string;
  title: string;
  domain: ProblemDomainKind;
  sha256: string;
  payload: unknown;
  parameters?: Record<string, string | number | boolean>;
}

export type CertificateKind =
  | 'SAT_MODEL'
  | 'RUP_PROOF'
  | 'DRAT_PROOF'
  | 'LRAT_PROOF'
  | 'FARKAS_Q'
  | 'PRIMAL_Q'
  | 'F2_GAUSSIAN_REFUTATION'
  | 'PC_F2_WITNESS'
  | 'PC_Q_WITNESS'
  | 'ADDITION_CHAIN_WITNESS'
  | 'GRAPH_ISOMORPHISM_BIJECTION'
  | 'LEAN4_SOURCE'
  | 'SMT2_SOURCE';

export interface CertificateArtifact {
  canonicalId?: string;
  sha256?: string;
  kind: CertificateKind;
  formatVersion: string;
  content: string;
  verifiedBy: string[];
  verified: boolean;
  epistemicStatus?: EpistemicStatus;
  verificationDetails: string;
}

export interface ProofTreeNode {
  nodeId: string;
  parentId: string | null;
  decisionLiteral: number | null;
  decisionLevel: number;
  status: 'OPEN' | 'CERTIFIED_UNSAT' | 'SAT_FOUND';
  learnedClausesCount: number;
  rupSteps: string[];
  childrenIds: string[];
}

export interface IncrementalProofTree {
  sessionId: string;
  problemHash: string;
  numVars: number;
  numBaseClauses: number;
  status: 'IN_PROGRESS' | 'SAT' | 'UNSAT';
  model: number[] | null;
  totalConflicts: number;
  reusedCertifiedBranches: number;
  nodes: Record<string, ProofTreeNode>;
  rootId: string;
  openQueue: string[];
  globalLearnedClauses: number[][];
  globalRupSteps: string[];
  updatedAt: string;
}

export type ScientificClassification =
  | 'BINGO INTERMEDIAR'
  | 'CANDIDAT BINGO MONDIAL'
  | 'IPOTEZĂ DESCHISĂ'
  | 'REZULTAT NEGATIV';

export type EpistemicCategory =
  | 'DEMONSTRATED_MATHEMATICAL'
  | 'EXPERIMENTAL_FINITE'
  | 'UNVERIFIED_HYPOTHESIS'
  | 'OPEN_HYPOTHESIS'
  | 'KNOWN_INTERNATIONAL_RESULT'
  | 'POTENTIAL_ORIGINAL_CONTRIBUTION';

export interface ConjectureRecord {
  id: string;
  canonicalHash?: string;
  statement: string;
  family: string;
  status: 'OPEN' | 'REFUTED_COUNTEREXAMPLE' | 'VERIFIED_FINITE' | 'PROVEN_CONSTRUCTIVE';
  classification: ScientificClassification;
  epistemicCategory?: EpistemicCategory;
  epistemicStatus?: EpistemicStatus;
  testedRange: string;
  counterexample: unknown | null;
  proofOrEvidence: string;
  createdAt: string;
}

export interface LemmaRecord {
  id: string;
  canonicalHash?: string;
  name: string;
  domain: ProblemDomainKind;
  formalStatement: string;
  proofMethod: string;
  verifiedIndependently: boolean;
  classification: ScientificClassification;
  epistemicCategory?: EpistemicCategory;
  epistemicStatus?: EpistemicStatus;
}

export interface ExperimentRecord {
  id: string;
  canonicalHash?: string;
  timestamp: string;
  category:
    | 'CDCL_SAT'
    | 'DRAT_LRAT'
    | 'INCREMENTAL_PROOF'
    | 'HYBRID_SOLVER'
    | 'CONJECTURE_SEARCH'
    | 'SCALING_BENCHMARK'
    | 'FARKAS_EXACT'
    | 'COUNTEREXAMPLE_SEARCH'
    | 'MASSIVE_REGRESSION'
    | 'ADDITION_CHAIN'
    | 'AUTONOMOUS_DISCOVERY';
  title: string;
  inputHash: string;
  outcome: string;
  verifiedIndependently: boolean;
  isNegativeResult: boolean;
  classification?: ScientificClassification;
  metrics: Record<string, string | number | boolean>;
  notes: string;
  artifacts?: Partial<Record<'dimacs' | 'drat' | 'lrat' | 'smt2' | 'lean4', string>>;
}

export interface XilonCanonicalBundle {
  bundleVersion: 'xilon-unification/v2';
  exportedAt: string;
  deduplicatedCount: number;
  problems: ProblemSpec[];
  graphs: GraphArtifact[];
  symbolicExpressions: SymbolicExpressionArtifact[];
  lemmas: LemmaRecord[];
  conjectures: ConjectureRecord[];
  certificates: CertificateArtifact[];
  proofTrees: IncrementalProofTree[];
  experiments: ExperimentRecord[];
  parametricProofs?: unknown[];
  transferCertificates?: unknown[];
}

export interface XilonBridgePayload {
  protocol: 'xilonai-xilon-bridge/v1' | 'xilonai-xilon-bridge/v2';
  problem: ProblemSpec;
  certificates: CertificateArtifact[];
  lemmas: LemmaRecord[];
  conjectures: ConjectureRecord[];
  incrementalTree?: IncrementalProofTree;
  symbolicArtifacts?: SymbolicExpressionArtifact[];
  graphArtifacts?: GraphArtifact[];
  transferCertificates?: unknown[];
  parametricProofs?: unknown[];
}
