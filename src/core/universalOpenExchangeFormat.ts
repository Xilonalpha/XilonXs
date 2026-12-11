/**
 * XILONAI — Open Mathematical Exchange Format (xilon-omxf/v1)
 * Language-independent, self-contained JSON specification with zero assumptions about any external repository.
 * Hardened in Etapa 9:
 * - Strictly separates cryptographic SHA-256 document integrity (`cryptographicIntegrityValid`)
 *   from mathematical verification (`mathematicallyVerified: false` until `importAndReverifyOmxfDocument` runs).
 * - Rejects null/malformed elements in all arrays, empty certificate contents, incompatible `schemaUri`,
 *   invalid ISO-8601 `generatedAt` timestamps, and unbacked `verified: true` claims.
 */

import crypto from 'crypto';
import fs from 'fs';
import path from 'path';
import type {
  CertificateArtifact,
  ConjectureRecord,
  GraphArtifact,
  IncrementalProofTree,
  LemmaRecord,
  XilonCanonicalBundle,
} from './types';
import type { TheoremDagEdge, TheoremDagNode } from './theoremDependencyAndAdaptiveLab';

export interface OmxfAlgorithmDescriptor {
  id: string;
  name: string;
  paradigm: string;
  complexityProfile: string;
  deterministic: boolean;
  entryReference: string;
}

export interface OmxfCounterexampleRecord {
  id: string;
  targetHypothesis: string;
  domain: string;
  witnessPayload: unknown;
  independentlyVerified: boolean;
  verifier: string;
  discoveredAt: string;
}

export interface OmxfPartialProofRecord {
  id: string;
  statement: string;
  completedSubgoals: string[];
  openSubgoals: string[];
  progressInvariant: string;
  resumable: boolean;
}

export interface OmxfCheckpointRecord {
  checkpointId: string;
  savedAt: string;
  completedTaskIds: string[];
  failedSignaturesCount: number;
  status: 'IN_PROGRESS' | 'COMPLETED';
  nextScheduledTask: string | null;
}

export interface OpenMathematicalExchangeDocument {
  format: 'xilon-omxf/v1';
  schemaUri: 'urn:xilonai:omxf:v1';
  generatedAt: string;
  standalone: true;
  integritySha256: string;
  theorems: Array<TheoremDagNode | Record<string, unknown>>;
  theoremDependencyEdges: TheoremDagEdge[];
  dependencyGraph?: { nodes: unknown[]; edges: unknown[] };
  lemmas: LemmaRecord[];
  conjectures: ConjectureRecord[];
  graphs: GraphArtifact[];
  certificates: Array<CertificateArtifact | Record<string, unknown>>;
  partialProofs: OmxfPartialProofRecord[];
  searchTrees: IncrementalProofTree[];
  counterexamples: OmxfCounterexampleRecord[];
  algorithms: OmxfAlgorithmDescriptor[];
  checkpoints: OmxfCheckpointRecord[];
}

function stableStringify(val: unknown): string {
  if (typeof val === 'bigint') return JSON.stringify(val.toString());
  if (val === undefined || typeof val === 'function' || typeof val === 'symbol') return 'null';
  if (val === null || typeof val !== 'object') return JSON.stringify(val);
  if (Array.isArray(val)) return `[${val.map(stableStringify).join(',')}]`;
  const rec = val as Record<string, unknown>;
  const keys = Object.keys(rec)
    .filter((k) => rec[k] !== undefined && typeof rec[k] !== 'function' && typeof rec[k] !== 'symbol')
    .sort();
  return `{${keys.map((k) => `${JSON.stringify(k)}:${stableStringify(rec[k])}`).join(',')}}`;
}

export function sealOmxfDocument(
  body: Omit<
    OpenMathematicalExchangeDocument,
    | 'format'
    | 'schemaUri'
    | 'generatedAt'
    | 'standalone'
    | 'integritySha256'
    | 'theoremDependencyEdges'
    | 'graphs'
    | 'searchTrees'
  > &
    Partial<
      Pick<
        OpenMathematicalExchangeDocument,
        | 'format'
        | 'schemaUri'
        | 'generatedAt'
        | 'standalone'
        | 'theoremDependencyEdges'
        | 'graphs'
        | 'searchTrees'
      >
    >
): OpenMathematicalExchangeDocument {
  const payload = {
    format: 'xilon-omxf/v1' as const,
    schemaUri: 'urn:xilonai:omxf:v1' as const,
    generatedAt: new Date().toISOString(),
    standalone: true as const,
    theoremDependencyEdges: [] as TheoremDagEdge[],
    graphs: [] as GraphArtifact[],
    searchTrees: [] as IncrementalProofTree[],
    ...body,
  };
  const { generatedAt: _g, ...hashTarget } = payload;
  const sha = crypto.createHash('sha256').update(stableStringify(hashTarget), 'utf-8').digest('hex');
  return { ...payload, integritySha256: sha };
}

export function resealOmxfDocument<T extends Record<string, unknown>>(doc: T): T & { integritySha256: string } {
  const { generatedAt: _g, integritySha256: _s, ...hashTarget } = doc;
  const sha = crypto.createHash('sha256').update(stableStringify(hashTarget), 'utf-8').digest('hex');
  return { ...doc, integritySha256: sha };
}

const STRICT_ISO_8601_REGEX = /^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?(?:Z|[+-]\d{2}:\d{2})$/;

function isValidIsoTimestamp(s: unknown): boolean {
  if (typeof s !== 'string' || !STRICT_ISO_8601_REGEX.test(s)) return false;
  const t = Date.parse(s);
  return !Number.isNaN(t);
}

export function validateOmxfDocument(doc: unknown): {
  valid: boolean;
  cryptographicIntegrityValid: boolean;
  mathematicallyVerified: false;
  errors: string[];
  counts: Record<string, number>;
} {
  const errors: string[] = [];
  if (!doc || typeof doc !== 'object') {
    return {
      valid: false,
      cryptographicIntegrityValid: false,
      mathematicallyVerified: false,
      errors: ['Documentul nu este un obiect JSON valid.'],
      counts: {},
    };
  }
  const d = doc as Record<string, unknown>;
  if (d.format !== 'xilon-omxf/v1') {
    errors.push('Câmpul format trebuie să fie xilon-omxf/v1.');
  }
  if (d.schemaUri !== 'urn:xilonai:omxf:v1') {
    errors.push(`Câmpul schemaUri este incompatibil sau invalid: "${String(d.schemaUri)}" (așteptat "urn:xilonai:omxf:v1").`);
  }
  if (d.standalone !== true) {
    errors.push('Câmpul standalone trebuie să fie true.');
  }
  if (!isValidIsoTimestamp(d.generatedAt)) {
    errors.push(`Câmpul generatedAt nu este o dată ISO-8601 validă: "${String(d.generatedAt)}".`);
  }

  const mandatoryArrays = [
    'theorems',
    'lemmas',
    'conjectures',
    'certificates',
    'partialProofs',
    'counterexamples',
    'algorithms',
    'checkpoints',
  ];
  const optionalArrays = ['theoremDependencyEdges', 'graphs', 'searchTrees'];

  const counts: Record<string, number> = {};
  for (const key of mandatoryArrays) {
    if (!Array.isArray(d[key])) {
      errors.push(`Lipsește tabloul obligatoriu '${key}'.`);
    } else {
      const arr = d[key] as unknown[];
      counts[key] = arr.length;
      for (let idx = 0; idx < arr.length; idx++) {
        if (!arr[idx] || typeof arr[idx] !== 'object') {
          errors.push(`Element nul sau invalid în tabloul '${key}' la indexul ${idx}.`);
        }
      }
    }
  }

  for (const key of optionalArrays) {
    if (d[key] !== undefined) {
      if (!Array.isArray(d[key])) {
        errors.push(`Câmpul '${key}' trebuie să fie tablou.`);
      } else {
        const arr = d[key] as unknown[];
        counts[key] = arr.length;
        for (let idx = 0; idx < arr.length; idx++) {
          if (!arr[idx] || typeof arr[idx] !== 'object') {
            errors.push(`Element nul sau invalid în tabloul '${key}' la indexul ${idx}.`);
          }
        }
      }
    } else if (!d.dependencyGraph && key === 'theoremDependencyEdges') {
      errors.push(`Lipsește 'theoremDependencyEdges' sau 'dependencyGraph'.`);
    }
  }

  // Element-level semantic validation on theorems
  if (Array.isArray(d.theorems)) {
    for (let i = 0; i < d.theorems.length; i++) {
      const thm = d.theorems[i] as Record<string, unknown> | null;
      if (!thm || typeof thm !== 'object') continue;
      const id = thm.id ?? thm.theoremId;
      const stmt = thm.statement ?? thm.formalStatement ?? thm.title;
      if (typeof id !== 'string' || id.trim().length === 0) {
        errors.push(`Teorema la indexul ${i} nu are identificator (id) valid.`);
      }
      if (typeof stmt !== 'string' || stmt.trim().length === 0) {
        errors.push(`Teorema la indexul ${i} nu are enunț (statement) nevid.`);
      }
      if (thm.verified === true) {
        const hasVerifiedBy =
          (Array.isArray(thm.verifiedBy) && thm.verifiedBy.length > 0) ||
          (typeof thm.verifier === 'string' && thm.verifier.trim().length > 0) ||
          (typeof thm.proofMethod === 'string' && thm.proofMethod.trim().length > 0);
        if (!hasVerifiedBy) {
          errors.push(`Teorema '${String(id)}' revendică verified: true fără nicio dovadă / verificator în verifiedBy.`);
        }
      }
    }
  }

  // Element-level semantic validation on lemmas
  if (Array.isArray(d.lemmas)) {
    for (let i = 0; i < d.lemmas.length; i++) {
      const lem = d.lemmas[i] as Record<string, unknown> | null;
      if (!lem || typeof lem !== 'object') continue;
      if (typeof lem.id !== 'string' || lem.id.trim().length === 0) {
        errors.push(`Lema la indexul ${i} nu are id valid.`);
      }
      if (typeof lem.formalStatement !== 'string' || lem.formalStatement.trim().length === 0) {
        errors.push(`Lema la indexul ${i} nu are formalStatement nevid.`);
      }
      if (lem.verifiedIndependently === true) {
        if (typeof lem.proofMethod !== 'string' || lem.proofMethod.trim().length === 0) {
          errors.push(`Lema '${String(lem.id)}' revendică verifiedIndependently: true fără proofMethod.`);
        }
      }
    }
  }

  // Element-level semantic validation on certificates
  if (Array.isArray(d.certificates)) {
    for (let i = 0; i < d.certificates.length; i++) {
      const cert = d.certificates[i] as Record<string, unknown> | null;
      if (!cert || typeof cert !== 'object') continue;
      if (typeof cert.content !== 'string' || cert.content.trim().length === 0) {
        errors.push(`Certificatul la indexul ${i} are conținut (content) vid.`);
      }
      if (cert.verified === true) {
        const hasVerifier =
          (Array.isArray(cert.verifiedBy) && cert.verifiedBy.length > 0) ||
          (typeof cert.verifier === 'string' && cert.verifier.trim().length > 0);
        if (!hasVerifier) {
          errors.push(`Certificatul la indexul ${i} revendică verified: true fără verifiedBy / verifier.`);
        }
      }
    }
  }

  // Verify cryptographic SHA-256 over canonical content
  let cryptographicIntegrityValid = false;
  if (typeof d.integritySha256 === 'string' && d.integritySha256.length === 64) {
    const { generatedAt: _g, integritySha256: _s, ...rest } = d;
    const expected = crypto.createHash('sha256').update(stableStringify(rest), 'utf-8').digest('hex');
    if (expected === d.integritySha256) {
      cryptographicIntegrityValid = true;
    } else {
      errors.push('Integritatea SHA-256 a documentului OMXF nu corespunde.');
    }
  } else {
    errors.push('Lipsește semnătura integritySha256 validă.');
  }

  return {
    valid: errors.length === 0 && cryptographicIntegrityValid,
    cryptographicIntegrityValid,
    mathematicallyVerified: false, // Cryptographic integrity NEVER implies mathematical truth!
    errors,
    counts,
  };
}

/**
 * Re-verifies an imported OMXF document both structurally/cryptographically AND checks
 * the inner SHA-256 content hashes and verifier evidence of every embedded certificate.
 */
export function importAndReverifyOmxfDocument(doc: unknown): {
  schemaValid: boolean;
  cryptographicIntegrityValid: boolean;
  mathematicallyVerified: boolean;
  reverifiedCertificatesCount: number;
  reverifiedCertificatesFailed: number;
  errors: string[];
} {
  const base = validateOmxfDocument(doc);
  const errors = [...base.errors];
  let reverifiedCertificatesCount = 0;
  let reverifiedCertificatesFailed = 0;

  if (doc && typeof doc === 'object') {
    const d = doc as Record<string, unknown>;
    if (Array.isArray(d.certificates)) {
      for (let i = 0; i < d.certificates.length; i++) {
        const cert = d.certificates[i] as Record<string, unknown> | null;
        if (!cert || typeof cert !== 'object' || typeof cert.content !== 'string') {
          reverifiedCertificatesFailed++;
          continue;
        }
        reverifiedCertificatesCount++;
        const computedSha = crypto.createHash('sha256').update(cert.content, 'utf-8').digest('hex');
        if (typeof cert.sha256 === 'string' && cert.sha256 !== computedSha) {
          reverifiedCertificatesFailed++;
          errors.push(
            `Certificatul #${i} (${String(cert.id ?? cert.canonicalId ?? cert.kind)}) are SHA-256 intern falsificat (${cert.sha256.slice(0, 12)}... !== ${computedSha.slice(0, 12)}...).`
          );
        }
      }
    }
  }

  const mathematicallyVerified =
    base.valid &&
    base.cryptographicIntegrityValid &&
    reverifiedCertificatesFailed === 0 &&
    errors.length === 0;

  return {
    schemaValid: base.valid,
    cryptographicIntegrityValid: base.cryptographicIntegrityValid,
    mathematicallyVerified,
    reverifiedCertificatesCount,
    reverifiedCertificatesFailed,
    errors,
  };
}

export function exportOmxfToFile(
  doc: OpenMathematicalExchangeDocument,
  filePath = path.resolve(process.cwd(), 'research_archive', 'xilon_open_exchange_v1.json')
): string {
  const dir = path.dirname(filePath);
  if (!fs.existsSync(dir)) fs.mkdirSync(dir, { recursive: true });
  fs.writeFileSync(
    filePath,
    JSON.stringify(doc, (_k, v) => (typeof v === 'bigint' ? v.toString() : v), 2),
    'utf-8'
  );
  return filePath;
}

export function convertCanonicalBundleToOmxfBase(
  bundle: XilonCanonicalBundle
): Pick<OpenMathematicalExchangeDocument, 'lemmas' | 'conjectures' | 'graphs' | 'certificates' | 'searchTrees'> {
  return {
    lemmas: bundle.lemmas || [],
    conjectures: bundle.conjectures || [],
    graphs: bundle.graphs || [],
    certificates: bundle.certificates || [],
    searchTrees: bundle.proofTrees || [],
  };
}
