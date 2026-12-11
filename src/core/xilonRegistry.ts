import crypto from 'crypto';
import fs from 'fs';
import path from 'path';
import type {
  CertificateArtifact,
  ConjectureRecord,
  ExperimentRecord,
  GraphArtifact,
  IncrementalProofTree,
  LemmaRecord,
  ProblemSpec,
  SymbolicExpressionArtifact,
  SymbolicExpressionNode,
  XilonCanonicalBundle,
} from './types';

function canonicalStringify(value: unknown): string {
  if (value === null || typeof value !== 'object') {
    return JSON.stringify(value);
  }
  if (Array.isArray(value)) {
    return `[${value.map((v) => canonicalStringify(v)).join(',')}]`;
  }
  const keys = Object.keys(value as Record<string, unknown>).sort();
  return `{${keys
    .map((k) => `${JSON.stringify(k)}:${canonicalStringify((value as Record<string, unknown>)[k])}`)
    .join(',')}}`;
}

export function computeCanonicalSha256(value: unknown): string {
  return crypto.createHash('sha256').update(canonicalStringify(value), 'utf-8').digest('hex');
}

export function buildCanonicalGraphArtifact(
  numVertices: number,
  rawEdges: Array<[number, number]>,
  wlInvariant?: string,
  metadata?: Record<string, string | number | boolean>
): GraphArtifact {
  const normalizedEdges = rawEdges
    .map(([u, v]): [number, number] => (u <= v ? [u, v] : [v, u]))
    .sort((a, b) => (a[0] !== b[0] ? a[0] - b[0] : a[1] - b[1]));
  const hash = computeCanonicalSha256({ numVertices, edges: normalizedEdges });
  return {
    canonicalId: `graph_${hash}`,
    sha256: hash,
    numVertices,
    edges: normalizedEdges,
    directed: false,
    wlInvariant,
    metadata,
  };
}

export function buildSymbolicArtifact(
  pretty: string,
  ast: SymbolicExpressionNode
): SymbolicExpressionArtifact {
  const hash = computeCanonicalSha256(ast);
  return {
    canonicalId: `sym_${hash}`,
    sha256: hash,
    pretty,
    ast,
  };
}

const DEFAULT_BUNDLE_PATH = path.resolve(
  process.cwd(),
  'research_archive',
  'xilon_canonical_bundle.json'
);

/**
 * Canonical Registry eliminating double-counting (eliminarea dublei numărări)
 * and enabling export/import & resume across XILONAI and XILON PROOF ENGINE.
 */
export class XilonCanonicalRegistry {
  private problems = new Map<string, ProblemSpec>();
  private graphs = new Map<string, GraphArtifact>();
  private symbolics = new Map<string, SymbolicExpressionArtifact>();
  private lemmas = new Map<string, LemmaRecord>();
  private conjectures = new Map<string, ConjectureRecord>();
  private certificates = new Map<string, CertificateArtifact>();
  private proofTrees = new Map<string, IncrementalProofTree>();
  private experiments = new Map<string, ExperimentRecord>();
  private parametricProofs = new Map<string, unknown>();
  private transferCertificates = new Map<string, unknown>();
  private deduplicatedSkipped = 0;

  registerProblem(p: ProblemSpec): { added: boolean; canonicalId: string } {
    const hash = p.sha256 || computeCanonicalSha256(p.payload);
    const cid = p.canonicalId || `prob_${hash}`;
    if (this.problems.has(cid)) {
      this.deduplicatedSkipped++;
      return { added: false, canonicalId: cid };
    }
    this.problems.set(cid, { ...p, canonicalId: cid, sha256: hash });
    return { added: true, canonicalId: cid };
  }

  registerGraph(g: GraphArtifact): { added: boolean; canonicalId: string } {
    if (this.graphs.has(g.canonicalId)) {
      this.deduplicatedSkipped++;
      return { added: false, canonicalId: g.canonicalId };
    }
    this.graphs.set(g.canonicalId, g);
    return { added: true, canonicalId: g.canonicalId };
  }

  registerSymbolic(s: SymbolicExpressionArtifact): { added: boolean; canonicalId: string } {
    if (this.symbolics.has(s.canonicalId)) {
      this.deduplicatedSkipped++;
      return { added: false, canonicalId: s.canonicalId };
    }
    this.symbolics.set(s.canonicalId, s);
    return { added: true, canonicalId: s.canonicalId };
  }

  registerLemma(l: LemmaRecord): { added: boolean; canonicalHash: string } {
    const hash =
      l.canonicalHash ||
      computeCanonicalSha256({ domain: l.domain, formalStatement: l.formalStatement });
    if (this.lemmas.has(hash)) {
      this.deduplicatedSkipped++;
      return { added: false, canonicalHash: hash };
    }
    this.lemmas.set(hash, { ...l, canonicalHash: hash });
    return { added: true, canonicalHash: hash };
  }

  registerConjecture(c: ConjectureRecord): { added: boolean; canonicalHash: string } {
    const hash =
      c.canonicalHash ||
      computeCanonicalSha256({ family: c.family, statement: c.statement, status: c.status });
    if (this.conjectures.has(hash)) {
      this.deduplicatedSkipped++;
      return { added: false, canonicalHash: hash };
    }
    this.conjectures.set(hash, { ...c, canonicalHash: hash });
    return { added: true, canonicalHash: hash };
  }

  registerCertificate(cert: CertificateArtifact): { added: boolean; canonicalId: string } {
    const hash = cert.sha256 || computeCanonicalSha256({ kind: cert.kind, content: cert.content });
    const cid = cert.canonicalId || `cert_${hash}`;
    if (this.certificates.has(cid)) {
      this.deduplicatedSkipped++;
      return { added: false, canonicalId: cid };
    }
    this.certificates.set(cid, { ...cert, canonicalId: cid, sha256: hash });
    return { added: true, canonicalId: cid };
  }

  registerProofTree(tree: IncrementalProofTree): { added: boolean; sessionId: string } {
    const existed = this.proofTrees.has(tree.sessionId);
    this.proofTrees.set(tree.sessionId, tree);
    return { added: !existed, sessionId: tree.sessionId };
  }

  registerExperiment(exp: ExperimentRecord): { added: boolean; canonicalHash: string } {
    const hash =
      exp.canonicalHash ||
      computeCanonicalSha256({
        category: exp.category,
        title: exp.title,
        inputHash: exp.inputHash,
        outcome: exp.outcome,
      });
    if (this.experiments.has(hash)) {
      this.deduplicatedSkipped++;
      return { added: false, canonicalHash: hash };
    }
    this.experiments.set(hash, { ...exp, canonicalHash: hash });
    return { added: true, canonicalHash: hash };
  }

  registerParametricProof(proof: { id?: string } & Record<string, unknown>): {
    added: boolean;
    canonicalId: string;
  } {
    const cid = proof.id || `param_${computeCanonicalSha256(proof)}`;
    if (this.parametricProofs.has(cid)) {
      this.deduplicatedSkipped++;
      return { added: false, canonicalId: cid };
    }
    this.parametricProofs.set(cid, proof);
    return { added: true, canonicalId: cid };
  }

  registerTransferCertificate(cert: { id?: string } & Record<string, unknown>): {
    added: boolean;
    canonicalId: string;
  } {
    const cid = cert.id || `xfer_${computeCanonicalSha256(cert)}`;
    if (this.transferCertificates.has(cid)) {
      this.deduplicatedSkipped++;
      return { added: false, canonicalId: cid };
    }
    this.transferCertificates.set(cid, cert);
    return { added: true, canonicalId: cid };
  }

  hasValidatedLemma(domain: ProblemSpec['domain'], formalStatement: string): LemmaRecord | null {
    const hash = computeCanonicalSha256({ domain, formalStatement });
    return this.lemmas.get(hash) ?? null;
  }

  exportBundle(filePath = DEFAULT_BUNDLE_PATH): XilonCanonicalBundle {
    const bundle: XilonCanonicalBundle = {
      bundleVersion: 'xilon-unification/v2',
      exportedAt: new Date().toISOString(),
      deduplicatedCount: this.deduplicatedSkipped,
      problems: Array.from(this.problems.values()),
      graphs: Array.from(this.graphs.values()),
      symbolicExpressions: Array.from(this.symbolics.values()),
      lemmas: Array.from(this.lemmas.values()),
      conjectures: Array.from(this.conjectures.values()),
      certificates: Array.from(this.certificates.values()),
      proofTrees: Array.from(this.proofTrees.values()),
      experiments: Array.from(this.experiments.values()),
      parametricProofs: Array.from(this.parametricProofs.values()),
      transferCertificates: Array.from(this.transferCertificates.values()),
    };
    const dir = path.dirname(filePath);
    if (!fs.existsSync(dir)) fs.mkdirSync(dir, { recursive: true });
    fs.writeFileSync(filePath, JSON.stringify(bundle, null, 2), 'utf-8');
    return bundle;
  }

  importBundle(bundle: XilonCanonicalBundle): {
    importedTotal: number;
    deduplicatedSkipped: number;
  } {
    let imported = 0;
    const beforeSkip = this.deduplicatedSkipped;
    for (const p of bundle.problems || []) if (this.registerProblem(p).added) imported++;
    for (const g of bundle.graphs || []) if (this.registerGraph(g).added) imported++;
    for (const s of bundle.symbolicExpressions || []) if (this.registerSymbolic(s).added) imported++;
    for (const l of bundle.lemmas || []) if (this.registerLemma(l).added) imported++;
    for (const c of bundle.conjectures || []) if (this.registerConjecture(c).added) imported++;
    for (const ct of bundle.certificates || []) if (this.registerCertificate(ct).added) imported++;
    for (const pt of bundle.proofTrees || []) if (this.registerProofTree(pt).added) imported++;
    for (const ex of bundle.experiments || []) if (this.registerExperiment(ex).added) imported++;
    for (const pp of bundle.parametricProofs || []) {
      if (this.registerParametricProof(pp as { id?: string } & Record<string, unknown>).added) imported++;
    }
    for (const tc of bundle.transferCertificates || []) {
      if (this.registerTransferCertificate(tc as { id?: string } & Record<string, unknown>).added) imported++;
    }
    return {
      importedTotal: imported,
      deduplicatedSkipped: this.deduplicatedSkipped - beforeSkip,
    };
  }

  static loadFromFile(filePath = DEFAULT_BUNDLE_PATH): XilonCanonicalRegistry {
    const reg = new XilonCanonicalRegistry();
    if (fs.existsSync(filePath)) {
      const raw = JSON.parse(fs.readFileSync(filePath, 'utf-8')) as XilonCanonicalBundle;
      reg.importBundle(raw);
    }
    return reg;
  }
}
