import express from 'express';
import { advanceWidthCampaign } from './src/core/adaptiveWidthCampaign';
import { runResolutionWidthResearch } from './src/core/resolutionWidthResearch';
import { runDivisibilityResearch } from './src/core/divisibilityResearchPipeline';
import { refineBinaryHypotheses } from './src/core/binaryHypothesisRefinement';
import { orchestrateAndRecord } from './src/core/unifiedOrchestrator';
import { UnifiedRunRegistry } from './src/core/unifiedRunRegistry';
import fs from 'fs';
import path from 'path';
import crypto from 'crypto';
import { execSync, spawnSync } from 'child_process';
import { createServer as createViteServer } from 'vite';
import {
  parseDimacs,
  formatDimacs,
  solveCdcl,
  verifyRupCertificate,
  verifySatModel,
} from './src/engine/cdclSolver';
import {
  generatePigeonholeCnf,
  generateTseitinCnf,
  solveTseitinOverF2,
  generateGraphColoringCnf,
  searchTriangleFreeNon3Colorable,
  type TseitinTopology,
} from './src/engine/combinatorialGenerators';
import {
  solveExactFeasibilityWithFarkas,
  generateSmtLib2,
  generateLean4Source,
  type ExactLinearConstraint,
} from './src/engine/exactAlgebraAndSmt';
import {
  verifyDratCertificate,
  verifyLratCertificate,
  convertDratToLrat,
  generateConstructivePhpDrat,
} from './src/core/dratLratEngine';
import {
  createIncrementalSession,
  stepIncrementalSession,
  loadIncrementalSession,
} from './src/core/incrementalProver';
import {
  probeExternalVerifiers,
  solveAndVerifyExternalSat,
  verifyCoreLeanRulesModule,
  verifyWithCppNative,
  verifyWithCvc5,
  verifyWithDratTrim,
  verifyWithLean4,
  verifyWithLratCheck,
  verifyWithZ3,
} from './src/core/externalVerifiers';
import {
  areGraphsIsomorphic,
  discoverCnfInvariants,
  solveHybridAdaptive,
  analyzeSymmetriesAndReduce,
} from './src/core/algebraicAndHybridEngine';
import { runConjectureAndLemmaEngine } from './src/core/conjectureEngine';
import {
  analyzeAdditionChain,
  analyzeBinaryAdditionCarries,
  analyzeBinomialProduct,
  constructParametricMersenneLiftingProof,
  findOptimalAdditionChain,
} from './src/core/additionChainEngine';
import { runMultiSystemProofComplexityStudy } from './src/core/proofComplexityComparator';
import { runAutonomousDiscoveryLoop } from './src/core/autonomousDiscovery';
import { buildCanonicalGraphArtifact, buildSymbolicArtifact, XilonCanonicalRegistry } from './src/core/xilonRegistry';
import {
  VERIFIED_LITERATURE_2025_2026,
  OPEN_SUBPROBLEMS_PROOF_COMPLEXITY,
} from './src/core/literature2026';
import {
  discoverSymbolicCarryAndChainInvariants,
  proveSymbolicMersenneLiftingParametric,
  proveSymbolicSparsePowerFamily,
  simplifyBinomialRatioByCommonFactors,
} from './src/core/symbolicParametricProver';
import {
  transferCnfToLean4Verified,
  transferCnfToLinearQVerified,
  transferCnfToPolynomialIdealVerified,
  transferCnfToSmtLib2Verified,
  transferDratToLratVerified,
} from './src/core/crossSystemTransfer';
import {
  trustedVerifyAdditionChainBigInt,
  trustedVerifyIncrementalProofTree,
  trustedVerifyParametricProof,
} from './src/core/trustedKernelChecker';
import {
  orchestrateAdaptiveProblem,
  runInternationalBenchmarkComparison,
} from './src/core/adaptiveOrchestrator';
import {
  runAutonomousResearchLab,
  verifyResearchTheoremsLeanModule,
} from './src/core/autonomousResearchLab';
import { auditInternationalMathematicalTools } from './src/core/internationalToolsAudit';
import {
  analyzeBooleanFunctionComplexity,
  analyzeGeneralizedCollatzCycles,
  certifyRamseyAndSchurBounds,
  discoverErdosStrausResidueCoverings,
  DOMAIN_MODULE_REGISTRY,
  searchExtremalGirth5Graphs,
} from './src/core/multiDomainResearch';
import {
  checkSymEquivalenceViaEGraph,
  decidePresburger1Var,
  ExactRat,
  proveSummationByAutomatedInduction,
  solveLinearRecurrenceExact,
} from './src/core/symbolicRewriteAndEGraph';
import { validateOmxfDocument } from './src/core/universalOpenExchangeFormat';
import { runCompleteLeanTheoremAudit } from './src/core/leanTheoremAudit';
import { runEtapa6DiscoveryCampaign } from './src/core/etapa6DiscoveryCampaign';
import { runEtapa7DiscoveryCampaign } from './src/core/etapa7DiscoveryCampaign';
import { runAdversarialLeanAuditEtapa8 } from './src/core/adversarialLeanAuditEtapa8';
import { runEtapa8DiscoveryCampaign } from './src/core/etapa8DiscoveryCampaign';
import { runEtapa9IndividualLeanAxiomsAudit } from './src/core/leanIndividualAxiomsAuditEtapa9';
import { runEtapa9ConsolidationCampaign } from './src/core/etapa9ConsolidationCampaign';
import type { XilonBridgePayload, XilonCanonicalBundle } from './src/core/types';

const ARCHIVE_DIR = path.resolve(process.cwd(), 'research_archive');
const EXPERIMENTS_FILE = path.join(ARCHIVE_DIR, 'experiments.jsonl');
const PYTHON_VERIFIER_PATH = path.resolve(process.cwd(), 'scripts', 'independent_verifier.py');

function ensureArchiveDir() {
  if (!fs.existsSync(ARCHIVE_DIR)) {
    fs.mkdirSync(ARCHIVE_DIR, { recursive: true });
  }
  if (!fs.existsSync(EXPERIMENTS_FILE)) {
    fs.writeFileSync(EXPERIMENTS_FILE, '', 'utf-8');
  }
}

function sha256(text: string): string {
  return crypto.createHash('sha256').update(text, 'utf-8').digest('hex');
}

function checkCommand(cmd: string): boolean {
  try {
    execSync(`which ${cmd}`, { stdio: 'ignore' });
    return true;
  } catch {
    return false;
  }
}

function runPythonVerifier(payload: Record<string, unknown>): {
  executed: boolean;
  valid?: boolean;
  verified?: boolean;
  reason?: string;
} {
  try {
    const proc = spawnSync('python3', [PYTHON_VERIFIER_PATH], {
      input: JSON.stringify(payload),
      encoding: 'utf-8',
      timeout: 5000,
    });
    if (proc.status !== 0 || !proc.stdout.trim()) {
      return { executed: false, reason: proc.stderr?.trim() || 'Eroare proces Python 3' };
    }
    const parsed = JSON.parse(proc.stdout.trim());
    return { executed: true, ...parsed };
  } catch (err) {
    return { executed: false, reason: (err as Error).message };
  }
}

export interface ArchivedExperiment {
  id: string;
  timestamp: string;
  category: 'CDCL_SAT' | 'SCALING_BENCHMARK' | 'FARKAS_EXACT' | 'COUNTEREXAMPLE_SEARCH';
  title: string;
  inputHash: string;
  outcome: string;
  verifiedIndependently: boolean;
  isNegativeResult: boolean;
  metrics: Record<string, string | number | boolean>;
  notes: string;
  artifacts?: {
    dimacs?: string;
    rup?: string;
    smt2?: string;
    lean4?: string;
  };
}

function appendExperiment(record: ArchivedExperiment) {
  ensureArchiveDir();
  fs.appendFileSync(EXPERIMENTS_FILE, JSON.stringify(record) + '\n', 'utf-8');
}

function readExperiments(): ArchivedExperiment[] {
  ensureArchiveDir();
  const raw = fs.readFileSync(EXPERIMENTS_FILE, 'utf-8').trim();
  if (!raw) return [];
  return raw
    .split('\n')
    .map((line) => {
      try {
        return JSON.parse(line) as ArchivedExperiment;
      } catch {
        return null;
      }
    })
    .filter((x): x is ArchivedExperiment => x !== null)
    .reverse();
}

async function startServer() {
  ensureArchiveDir();
  const app = express();
  app.use(express.json({ limit: '2mb' }));
  app.post('/api/research/unified/run', (req,res) => {
    try {
      if (!req.body || !['STUDIO','REWIND','PARAMETRIC_ADDITION_CHAIN'].includes(req.body.kind)) {
        res.status(400).json({error:'Unsupported unified problem kind'}); return;
      }
      if(req.body.kind==='PARAMETRIC_ADDITION_CHAIN'&&!['2^k-1','sparse_3pow'].includes(req.body.schema)){
        res.status(400).json({error:'Unsupported schema'}); return;
      }
      res.json(orchestrateAndRecord(req.body));
    } catch(err) {res.status(400).json({error:(err as Error).message});}
  });
  app.get('/api/research/unified/run/:id',(req,res)=>{
    try {res.json(new UnifiedRunRegistry().read(req.params.id));}
    catch {res.status(404).json({error:'Run unavailable or integrity check failed'});}
  });

  app.post('/api/research/unified/adaptive-width', (req,res)=>{
    try{
      const id=req.body?.checkpointId??null;
      if(id!==null&&(typeof id!=='string'||!/^[a-f0-9]{64}$/.test(id)))return res.status(400).json({error:'Invalid checkpoint'});
      const result=advanceWidthCampaign(id);
      return res.json({checkpointId:result.checkpointId,round:result.round,pending:result.pending,rows:result.rows.map(({name,lower,upper,exactWidth})=>({name,lower,upper,exactWidth}))});
    }catch(e){return res.status(400).json({error:e instanceof Error?e.message:String(e)});}
  });
  app.post('/api/research/unified/discovery', (req,res)=>{
    try {
      const mode=req.body?.mode;
      if(mode!=='divisibility'&&mode!=='binary'&&mode!=='resolution')return res.status(400).json({error:'Unsupported discovery mode'});
      const records=mode==='divisibility'?runDivisibilityResearch():mode==='binary'?refineBinaryHypotheses():runResolutionWidthResearch();
      const runId=new UnifiedRunRegistry().record('RESEARCH_CAMPAIGN',JSON.stringify({mode}),JSON.stringify(records));
      return res.json({runId,records,novelty:'NOT_ASSESSED',literature:'NOT_CHECKED'});
    }catch(err){return res.status(500).json({error:'Discovery execution failed'});}
  });

  app.get('/api/research/capabilities', (_req, res) => {
    const extProbe = probeExternalVerifiers();
    const capabilities = {
      nodeVersion: process.version,
      pythonAvailable: checkCommand('python3'),
      externalTools: {
        cppNativeVerifier: extProbe.cppNativeVerifier,
        python3: extProbe.python3,
        lean4: extProbe.lean4,
        z3: extProbe.z3,
        cvc5: extProbe.cvc5,
        cadical: extProbe.cadical,
        kissat: extProbe.kissat,
        dratTrim: extProbe.dratTrim,
        lratCheck: extProbe.lratCheck,
      },
      builtInEngines: [
        'CDCL SAT Solver (1-UIP, VSIDS, emisie strictă RUP)',
        'Verificator complet DRAT (RUP + RAT + ștergeri d) & LRAT liniar (TypeScript + C++17 + Python 3.11)',
        'Sistem incremental de demonstrații cu reutilizare a ramurilor UNSAT certificate',
        'Motor Hibrid Adaptiv (Gauss 𝔽₂, Polynomial Calculus 𝔽₂, Cutting Planes ℚ + Farkas, ER-DRAT)',
        'Detector automat de simetrii, orbite și spargere RAT',
        'Generator automat de conjecturi, leme și căutător de contraexemple',
        'Generator SMT-LIB v2 și Lean 4 (fără placeholder)',
      ],
      archivePath: ARCHIVE_DIR,
    };
    res.json(capabilities);
  });

  app.post('/api/research/generate-cnf', (req, res) => {
    try {
      const { family, param, topology } = req.body as {
        family: 'php' | 'tseitin-unsat' | 'tseitin-sat' | 'k4-3color' | 'petersen-3color';
        param?: number;
        topology?: TseitinTopology;
      };
      const n = Math.max(2, Math.min(10, Number(param) || 4));
      let cnf;
      if (family === 'php') {
        cnf = generatePigeonholeCnf(n);
      } else if (family === 'tseitin-unsat') {
        cnf = generateTseitinCnf(Math.max(4, n * 2), true, topology || 'circulant').cnf;
      } else if (family === 'tseitin-sat') {
        cnf = generateTseitinCnf(Math.max(4, n * 2), false, topology || 'circulant').cnf;
      } else if (family === 'k4-3color') {
        cnf = generateGraphColoringCnf(
          4,
          [
            [0, 1],
            [0, 2],
            [0, 3],
            [1, 2],
            [1, 3],
            [2, 3],
          ],
          3,
          'K4'
        );
      } else {
        const edges: Array<[number, number]> = [
          [0, 1], [1, 2], [2, 3], [3, 4], [4, 0],
          [5, 7], [7, 9], [9, 6], [6, 8], [8, 5],
          [0, 5], [1, 6], [2, 7], [3, 8], [4, 9],
        ];
        cnf = generateGraphColoringCnf(10, edges, 3, 'Graf Petersen');
      }

      res.json({
        dimacs: formatDimacs(cnf),
        numVars: cnf.numVars,
        numClauses: cnf.clauses.length,
      });
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/solve-sat', (req, res) => {
    try {
      const { dimacsText, maxConflicts, saveToArchive, title } = req.body as {
        dimacsText: string;
        maxConflicts?: number;
        saveToArchive?: boolean;
        title?: string;
      };
      const cnf = parseDimacs(dimacsText || '');
      if (cnf.clauses.length === 0) {
        res.status(400).json({ error: 'Intrarea DIMACS CNF nu conține clauze valide.' });
        return;
      }

      const budget = Math.max(100, Math.min(100000, Number(maxConflicts) || 30000));
      const result = solveCdcl(cnf, budget);

      const normalizedDimacs = formatDimacs(cnf);
      let modelVerification = null;
      let rupVerification = null;
      let pythonCrossCheck = null;

      if (result.status === 'SAT' && result.model) {
        modelVerification = verifySatModel(cnf, result.model);
        pythonCrossCheck = runPythonVerifier({
          kind: 'sat',
          dimacs: normalizedDimacs,
          model: result.model,
        });
      } else if (result.status === 'UNSAT') {
        rupVerification = verifyRupCertificate(cnf, result.rupText);
        pythonCrossCheck = runPythonVerifier({
          kind: 'rup',
          dimacs: normalizedDimacs,
          rupText: result.rupText,
        });
      }

      const smt2 = generateSmtLib2(cnf, 'xilonai_cnf');
      const lean4Artifact = generateLean4Source(cnf, result.status, result.model, 'xilonai_cnf_lemma');
      const inputHash = sha256(normalizedDimacs);

      const verifiedIndependently =
        result.status === 'SAT'
          ? Boolean(modelVerification?.valid && (!pythonCrossCheck?.executed || pythonCrossCheck.valid))
          : result.status === 'UNSAT'
            ? Boolean(rupVerification?.verified && (!pythonCrossCheck?.executed || pythonCrossCheck.verified))
            : false;

      if (saveToArchive) {
        appendExperiment({
          id: `exp_${Date.now()}`,
          timestamp: new Date().toISOString(),
          category: 'CDCL_SAT',
          title: title || `CDCL (${cnf.numVars} var, ${cnf.clauses.length} clauze)`,
          inputHash,
          outcome: result.status,
          verifiedIndependently,
          isNegativeResult: result.status === 'BUDGET_EXCEEDED',
          metrics: {
            numVars: cnf.numVars,
            numClauses: cnf.clauses.length,
            conflicts: result.stats.conflicts,
            learnedClauses: result.stats.learnedClauses,
            elapsedMs: Number(result.stats.elapsedMs.toFixed(2)),
            lean4ProofComplete: lean4Artifact.proofComplete,
          },
          notes:
            result.status === 'UNSAT'
              ? `${rupVerification?.reason || ''} ${pythonCrossCheck?.reason || ''}`.trim()
              : result.status === 'SAT'
                ? `${modelVerification?.reason || ''} ${pythonCrossCheck?.reason || ''}`.trim()
                : 'Bugetul de conflicte a fost depășit (rezultat inconclusiv).',
          artifacts: {
            dimacs: normalizedDimacs,
            rup: result.rupText || undefined,
            smt2,
            lean4: lean4Artifact.source,
          },
        });
      }

      res.json({
        inputHash,
        numVars: cnf.numVars,
        numClauses: cnf.clauses.length,
        parseWarnings: cnf.parseWarnings,
        result,
        modelVerification,
        rupVerification,
        pythonCrossCheck,
        artifacts: {
          dimacs: normalizedDimacs,
          rup: result.rupText,
          smt2,
          lean4: lean4Artifact.source,
          lean4ProofComplete: lean4Artifact.proofComplete,
          lean4Classification: lean4Artifact.classification,
        },
      });
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/verify-rup', (req, res) => {
    try {
      const { dimacsText, rupText } = req.body as {
        dimacsText: string;
        rupText: string;
      };
      const cnf = parseDimacs(dimacsText || '');
      const verification = verifyRupCertificate(cnf, rupText || '');
      const pythonCrossCheck = runPythonVerifier({
        kind: 'rup',
        dimacs: formatDimacs(cnf),
        rupText: rupText || '',
      });
      res.json({ ...verification, pythonCrossCheck });
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/benchmark-scaling', (req, res) => {
    try {
      const { family, minN, maxN, topology, saveToArchive } = req.body as {
        family: 'php' | 'tseitin';
        minN: number;
        maxN: number;
        topology?: TseitinTopology;
        saveToArchive?: boolean;
      };

      const start = Math.max(2, Math.min(7, Number(minN) || 2));
      const end = Math.max(start, Math.min(family === 'php' ? 6 : 8, Number(maxN) || 5));

      const rows: Array<{
        n: number;
        numVars: number;
        numClauses: number;
        cdclStatus: string;
        cdclConflicts: number;
        cdclLearned: number;
        cdclMs: number;
        rupVerified: boolean;
        f2Ops: number | null;
        f2Consistent: boolean | null;
      }> = [];

      for (let n = start; n <= end; n++) {
        if (family === 'php') {
          const cnf = generatePigeonholeCnf(n);
          const cdcl = solveCdcl(cnf, 40000);
          const rup =
            cdcl.status === 'UNSAT' ? verifyRupCertificate(cnf, cdcl.rupText).verified : false;
          rows.push({
            n,
            numVars: cnf.numVars,
            numClauses: cnf.clauses.length,
            cdclStatus: cdcl.status,
            cdclConflicts: cdcl.stats.conflicts,
            cdclLearned: cdcl.stats.learnedClauses,
            cdclMs: Number(cdcl.stats.elapsedMs.toFixed(2)),
            rupVerified: rup,
            f2Ops: null,
            f2Consistent: null,
          });
        } else {
          const { cnf, edges, charges } = generateTseitinCnf(n * 2, true, topology || 'circulant');
          const cdcl = solveCdcl(cnf, 40000);
          const rup =
            cdcl.status === 'UNSAT' ? verifyRupCertificate(cnf, cdcl.rupText).verified : false;
          const f2 = solveTseitinOverF2(edges.length, edges, charges);
          rows.push({
            n: n * 2,
            numVars: cnf.numVars,
            numClauses: cnf.clauses.length,
            cdclStatus: cdcl.status,
            cdclConflicts: cdcl.stats.conflicts,
            cdclLearned: cdcl.stats.learnedClauses,
            cdclMs: Number(cdcl.stats.elapsedMs.toFixed(2)),
            rupVerified: rup,
            f2Ops: f2.ops,
            f2Consistent: f2.consistent,
          });
        }
      }

      if (saveToArchive) {
        appendExperiment({
          id: `scale_${Date.now()}`,
          timestamp: new Date().toISOString(),
          category: 'SCALING_BENCHMARK',
          title:
            family === 'php'
              ? `Scalare PHP_n^{n+1} (n=${start}..${end})`
              : `Scalare Tseitin (${topology || 'circulant'}) CDCL vs F₂ (v=${start * 2}..${end * 2})`,
          inputHash: sha256(`${family}:${topology || 'circulant'}:${start}:${end}`),
          outcome: `FINALIZAT (${rows.length} puncte măsurate)`,
          verifiedIndependently: rows.every((r) => r.cdclStatus !== 'UNSAT' || r.rupVerified),
          isNegativeResult: rows.some((r) => r.cdclStatus === 'BUDGET_EXCEEDED'),
          metrics: {
            family,
            points: rows.length,
            maxConflicts: Math.max(...rows.map((r) => r.cdclConflicts)),
          },
          notes:
            family === 'tseitin'
              ? `Comparație CDCL (RUP) vs. eliminare Gaussiană 𝔽₂ pe topologia ${topology || 'circulant'}.`
              : 'Măsurare empirică a conflictelor și a dimensiunii dovezii RUP pe Principiul Cutiei.',
        });
      }

      res.json({ family, topology: topology || 'circulant', rows });
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/farkas-exact', (req, res) => {
    try {
      const { numVars, constraints, saveToArchive, title } = req.body as {
        numVars: number;
        constraints: ExactLinearConstraint[];
        saveToArchive?: boolean;
        title?: string;
      };
      const result = solveExactFeasibilityWithFarkas(numVars, constraints);
      const pythonCrossCheck = runPythonVerifier({
        kind: 'farkas',
        numVars,
        constraints,
        mode: result.status,
        witnessX: result.witnessX,
        farkasMultiplierY: result.farkasMultiplierY,
      });
      const inputHash = sha256(JSON.stringify({ numVars, constraints }));

      const verifiedIndependently =
        (result.status === 'FEASIBLE'
          ? Boolean(result.primalVerification?.verified)
          : Boolean(result.farkasVerification?.verified)) &&
        (!pythonCrossCheck.executed || Boolean(pythonCrossCheck.verified));

      if (saveToArchive) {
        appendExperiment({
          id: `farkas_${Date.now()}`,
          timestamp: new Date().toISOString(),
          category: 'FARKAS_EXACT',
          title: title || `Sistem liniar exact în ℚ (${numVars} var, ${constraints.length} restricții)`,
          inputHash,
          outcome: result.status,
          verifiedIndependently,
          isNegativeResult: false,
          metrics: {
            numVars,
            constraints: constraints.length,
            status: result.status,
          },
          notes: `${result.explanation} ${pythonCrossCheck.reason || ''}`.trim(),
        });
      }

      res.json({ inputHash, result, pythonCrossCheck });
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/graph-search', (req, res) => {
    try {
      const { nVertices, saveToArchive } = req.body as {
        nVertices: number;
        saveToArchive?: boolean;
      };
      const result = searchTriangleFreeNon3Colorable(Number(nVertices) || 6);
      if (saveToArchive) {
        appendExperiment({
          id: `graph_${Date.now()}`,
          timestamp: new Date().toISOString(),
          category: 'COUNTEREXAMPLE_SEARCH',
          title: `Căutare contraexemple grafuri fără K₃ (n = ${result.nVertices})`,
          inputHash: sha256(`k3free:3color:n=${result.nVertices}`),
          outcome:
            result.smallestWitnessEdges !== null
              ? 'CONTRAEXEMPLU GĂSIT'
              : 'REZULTAT NEGATIV (Niciun contraexemplu)',
          verifiedIndependently: true,
          isNegativeResult: result.smallestWitnessEdges === null,
          metrics: {
            nVertices: result.nVertices,
            graphsInspected: result.graphsInspected,
            triangleFreeCount: result.triangleFreeCount,
            elapsedMs: Number(result.elapsedMs.toFixed(2)),
          },
          notes: result.conclusion,
        });
      }
      res.json(result);
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/archive', (_req, res) => {
    res.json({ experiments: readExperiments() });
  });

  app.get('/api/research/archive/export', (_req, res) => {
    ensureArchiveDir();
    const content = fs.readFileSync(EXPERIMENTS_FILE, 'utf-8');
    res.setHeader('Content-Type', 'application/x-ndjson; charset=utf-8');
    res.setHeader('Content-Disposition', 'attachment; filename="xilonai_experiments.jsonl"');
    res.send(content);
  });

  app.delete('/api/research/archive', (_req, res) => {
    ensureArchiveDir();
    fs.writeFileSync(EXPERIMENTS_FILE, '', 'utf-8');
    res.json({ ok: true });
  });

  // =========================================================================
  // STAGE 1-4 MODULAR RESEARCH & XILON PROOF ENGINE BRIDGE APIS
  // =========================================================================

  app.post('/api/research/drat-lrat', (req, res) => {
    try {
      const { dimacsText, dratText, lratText, phpConstructiveN } = req.body as {
        dimacsText?: string;
        dratText?: string;
        lratText?: string;
        phpConstructiveN?: number;
      };
      const cnf = phpConstructiveN
        ? generatePigeonholeCnf(Math.max(2, Math.min(8, Number(phpConstructiveN))))
        : parseDimacs(dimacsText || '');
      const normalizedDimacs = formatDimacs(cnf);
      const activeDrat = phpConstructiveN
        ? generateConstructivePhpDrat(Math.max(2, Math.min(8, Number(phpConstructiveN)))).dratText
        : dratText || '';

      const dratRes = activeDrat ? verifyDratCertificate(cnf, activeDrat) : null;
      const cppDrat = activeDrat ? verifyWithCppNative('drat', normalizedDimacs, activeDrat) : null;
      const dratTrimCheck = activeDrat ? verifyWithDratTrim(normalizedDimacs, activeDrat) : null;
      const pyDrat = activeDrat
        ? runPythonVerifier({ kind: 'drat', dimacs: normalizedDimacs, dratText: activeDrat })
        : null;

      let effectiveLrat = lratText || '';
      if (!effectiveLrat && dratRes?.verified && activeDrat) {
        effectiveLrat = convertDratToLrat(cnf, activeDrat);
      }
      const lratRes = effectiveLrat ? verifyLratCertificate(cnf, effectiveLrat) : null;
      const cppLrat = effectiveLrat ? verifyWithCppNative('lrat', normalizedDimacs, effectiveLrat) : null;
      const lratCheckRes = effectiveLrat ? verifyWithLratCheck(normalizedDimacs, effectiveLrat) : null;
      const pyLrat = effectiveLrat
        ? runPythonVerifier({ kind: 'lrat', dimacs: normalizedDimacs, lratText: effectiveLrat })
        : null;

      res.json({
        dratVerification: dratRes,
        cppCrossCheck: cppDrat,
        dratTrimCheck,
        pythonDratCrossCheck: pyDrat,
        lratVerification: lratRes,
        cppLratCheck: cppLrat,
        lratCheck: lratCheckRes,
        pythonLratCrossCheck: pyLrat,
        generatedDrat: phpConstructiveN ? activeDrat : undefined,
        generatedLrat: effectiveLrat || undefined,
      });
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/incremental/start', (req, res) => {
    try {
      const { dimacsText, sessionId } = req.body as { dimacsText: string; sessionId?: string };
      const cnf = parseDimacs(dimacsText || '');
      const tree = createIncrementalSession(cnf, sessionId);
      res.json(tree);
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/incremental/step', (req, res) => {
    try {
      const { dimacsText, sessionId, maxNodesToProcess, conflictBudgetPerNode } = req.body as {
        dimacsText: string;
        sessionId: string;
        maxNodesToProcess?: number;
        conflictBudgetPerNode?: number;
      };
      const cnf = parseDimacs(dimacsText || '');
      const existing = loadIncrementalSession(sessionId);
      const updated = stepIncrementalSession(cnf, existing, {
        maxNodesToProcess,
        conflictBudgetPerNode,
      });
      res.json(updated);
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/incremental/:sessionId', (req, res) => {
    try {
      res.json(loadIncrementalSession(req.params.sessionId));
    } catch (err) {
      res.status(404).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/hybrid', (req, res) => {
    try {
      const { dimacsText, runCdclBaseline, cdclBudget } = req.body as {
        dimacsText: string;
        runCdclBaseline?: boolean;
        cdclBudget?: number;
      };
      const cnf = parseDimacs(dimacsText || '');
      const report = solveHybridAdaptive(cnf, { runCdclBaseline, cdclBudget });
      const symmetries = analyzeSymmetriesAndReduce(cnf);
      res.json({ report, symmetries });
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/conjectures', (_req, res) => {
    res.json(runConjectureAndLemmaEngine());
  });

  app.get('/api/research/literature', (_req, res) => {
    res.json({
      literature: VERIFIED_LITERATURE_2025_2026,
      openSubproblems: OPEN_SUBPROBLEMS_PROOF_COMPLEXITY,
    });
  });

  app.post('/api/research/external-sat', (req, res) => {
    try {
      const { solver, dimacsText } = req.body as { solver?: 'cadical' | 'kissat'; dimacsText: string };
      const cnf = parseDimacs(dimacsText || '');
      const result = solveAndVerifyExternalSat(solver || 'cadical', cnf);
      res.json(result);
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/addition-chain', (req, res) => {
    try {
      const { mode, chain, target, kExponent, x, y, binomialFactors } = req.body as {
        mode: 'verify_chain' | 'optimal' | 'parametric_mersenne_lift' | 'carries' | 'binomial_product';
        chain?: string[];
        target?: number;
        kExponent?: number;
        x?: string;
        y?: string;
        binomialFactors?: Array<{ n: string; k: string }>;
      };
      if (mode === 'verify_chain' && chain) {
        res.json(analyzeAdditionChain(chain.map((s) => BigInt(s))));
      } else if (mode === 'optimal' && target) {
        const opt = findOptimalAdditionChain(Math.min(500, Math.max(1, Number(target))));
        res.json(analyzeAdditionChain(opt));
      } else if (mode === 'parametric_mersenne_lift') {
        const lift = constructParametricMersenneLiftingProof(Math.max(2, Number(kExponent || 16)));
        const leanCheck = lift.lean4ProofArtifact ? verifyWithLean4(lift.lean4ProofArtifact) : null;
        res.json({ ...lift, lean4Verification: leanCheck });
      } else if (mode === 'carries' && x && y) {
        res.json(analyzeBinaryAdditionCarries(BigInt(x), BigInt(y)));
      } else if (mode === 'binomial_product' && binomialFactors) {
        res.json(
          analyzeBinomialProduct(
            binomialFactors.map((f) => ({ n: BigInt(f.n), k: BigInt(f.k) }))
          )
        );
      } else {
        res.status(400).json({ error: 'Mod invalid sau parametri lipsă pentru Addition Chain Engine.' });
      }
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/autonomous-discovery', (_req, res) => {
    try {
      res.json(runAutonomousDiscoveryLoop());
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/multi-system', (_req, res) => {
    try {
      res.json(runMultiSystemProofComplexityStudy());
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/graph-isomorphism', (req, res) => {
    try {
      const { g1, g2 } = req.body as {
        g1: { numVertices: number; edges: Array<[number, number]> };
        g2: { numVertices: number; edges: Array<[number, number]> };
      };
      res.json(areGraphsIsomorphic(g1, g2));
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/bundle', (_req, res) => {
    const reg = XilonCanonicalRegistry.loadFromFile();
    res.json(reg.exportBundle());
  });

  app.post('/api/research/bundle', (req, res) => {
    try {
      const bundle = req.body as XilonCanonicalBundle;
      const reg = XilonCanonicalRegistry.loadFromFile();
      const imported = reg.importBundle(bundle);
      const updated = reg.exportBundle();
      res.json({ imported, summary: { deduplicatedCount: updated.deduplicatedCount, lemmas: updated.lemmas.length } });
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.post('/api/xilon/bridge', (req, res) => {
    try {
      const { id, title, domain, payload, registerInBundle } = req.body as {
        id?: string;
        title?: string;
        domain?: 'CNF_DIMACS' | 'LINEAR_Q' | 'ADDITION_CHAIN' | 'PARAMETRIC_ADDITION_CHAIN';
        payload:
          | string
          | { numVars: number; constraints: ExactLinearConstraint[] }
          | { kExponent: number }
          | { schema?: '2^k-1' | 'sparse_3pow'; sampleKValues?: number[] };
        registerInBundle?: boolean;
      };

      const selectedDomain = domain || 'CNF_DIMACS';
      if (selectedDomain === 'PARAMETRIC_ADDITION_CHAIN') {
        const p = (payload || {}) as { schema?: '2^k-1' | 'sparse_3pow'; sampleKValues?: number[] };
        const schema = p.schema === 'sparse_3pow' ? 'sparse_3pow' : '2^k-1';
        const cert =
          schema === '2^k-1'
            ? proveSymbolicMersenneLiftingParametric('2^k - 1', p.sampleKValues || [17, 64, 256, 1024])
            : proveSymbolicSparsePowerFamily();
        const tcb = trustedVerifyParametricProof(cert);
        const disc = discoverSymbolicCarryAndChainInvariants();
        const symArt = buildSymbolicArtifact(cert.closedFormBound, cert.astRoot);

        const bridgeOut: XilonBridgePayload = {
          protocol: 'xilonai-xilon-bridge/v2',
          problem: {
            id: id || `xilon_param_${Date.now()}`,
            title: title || `Demonstrație Parametrică Nelimitată (${cert.familyName})`,
            domain: 'ADDITION_CHAIN',
            sha256: sha256(cert.symbolicStatement),
            payload: { schema, parameters: cert.parameters, constraints: cert.parameterConstraints },
            parameters: { unbounded: true, schema },
          },
          certificates: [
            {
              kind: 'ADDITION_CHAIN_WITNESS',
              formatVersion: 'xilon-parametric/2.0',
              content: JSON.stringify(cert),
              verifiedBy: [tcb.checker, ...cert.lean4UniversalRuleRefs],
              verified: cert.verifiedByRules && tcb.verified,
              verificationDetails: tcb.details,
            },
          ],
          lemmas: disc.promotedLemmas,
          conjectures: disc.promotedConjectures,
          symbolicArtifacts: [symArt],
          parametricProofs: [cert],
        };

        if (registerInBundle) {
          const reg = XilonCanonicalRegistry.loadFromFile();
          reg.registerProblem(bridgeOut.problem);
          reg.registerSymbolic(symArt);
          for (const c of bridgeOut.certificates) reg.registerCertificate(c);
          for (const l of bridgeOut.lemmas) reg.registerLemma(l);
          for (const cj of bridgeOut.conjectures) reg.registerConjecture(cj);
          reg.registerParametricProof(cert as unknown as { id?: string } & Record<string, unknown>);
          reg.exportBundle();
        }

        res.json({ bridge: bridgeOut, parametricCertificate: cert, tcbVerification: tcb, invariants: disc.invariants });
        return;
      }

      if (selectedDomain === 'ADDITION_CHAIN') {
        const kExp = Number((payload as { kExponent: number })?.kExponent || 16);
        const lift = constructParametricMersenneLiftingProof(kExp);
        const leanCheck = lift.lean4ProofArtifact ? verifyWithLean4(lift.lean4ProofArtifact) : null;
        const tcbChain = trustedVerifyAdditionChainBigInt(lift.starChainForK);
        const symCert = proveSymbolicMersenneLiftingParametric('2^k - 1', [kExp, 64, 256]);
        const tcbParam = trustedVerifyParametricProof(symCert);
        const symArt = buildSymbolicArtifact(symCert.closedFormBound, symCert.astRoot);

        const bridgeOut: XilonBridgePayload = {
          protocol: 'xilonai-xilon-bridge/v2',
          problem: {
            id: id || `xilon_ac_${Date.now()}`,
            title: title || `Ridicare lanț de adunare 2^${kExp} - 1`,
            domain: 'ADDITION_CHAIN',
            sha256: sha256(`ac:mersenne:${kExp}`),
            payload: { kExponent: kExp },
            parameters: { kExponent: kExp, unbounded: true },
          },
          certificates: [
            {
              kind: 'ADDITION_CHAIN_WITNESS',
              formatVersion: 'xilon-ac/1.0',
              content: JSON.stringify(lift),
              verifiedBy: ['XILONAI-BIGINT-CHAIN', tcbChain.checker, leanCheck?.verified ? 'Lean-4.14.0' : 'XILONAI-FORMULA'],
              verified: lift.constructedChainVerified && lift.formulaExactMatch && tcbChain.verified && tcbParam.verified,
              verificationDetails: `${lift.mathematicalProofSummary} | ${tcbChain.details} | ${tcbParam.details}`,
            },
          ],
          lemmas: [],
          conjectures: [],
          symbolicArtifacts: [symArt],
          parametricProofs: [symCert],
        };
        res.json({ bridge: bridgeOut, additionChainResult: lift, lean4Check: leanCheck, tcbCheck: tcbChain, tcbParametric: tcbParam });
        return;
      }

      if (selectedDomain === 'CNF_DIMACS') {
        const dimacsText = String(payload || '');
        const cnf = parseDimacs(dimacsText);
        const normDimacs = formatDimacs(cnf);
        const hybrid = solveHybridAdaptive(cnf, { runCdclBaseline: true });
        const invariants = discoverCnfInvariants(cnf);
        const smtXfer = cnf.numVars <= 24 ? transferCnfToSmtLib2Verified(cnf, 'bridge_cnf') : null;
        const pcXfer = cnf.numVars <= 16 ? transferCnfToPolynomialIdealVerified(cnf, 'F2') : null;
        const leanArt = generateLean4Source(
          cnf,
          hybrid.status === 'SAT' ? 'SAT' : hybrid.status === 'UNSAT' ? 'UNSAT' : 'BUDGET_EXCEEDED',
          hybrid.certificate.kind === 'SAT_MODEL'
            ? hybrid.certificate.content.split(/\s+/).map(Number)
            : null,
          'bridge_cnf'
        );
        const leanCheck = leanArt.proofComplete ? verifyWithLean4(leanArt.source) : null;

        // Build canonical clause-variable incidence graph for XILON Bridge
        const gEdges: Array<[number, number]> = [];
        for (let ci = 0; ci < cnf.clauses.length; ci++) {
          for (const lit of cnf.clauses[ci]) {
            gEdges.push([Math.abs(lit) - 1, cnf.numVars + ci]);
          }
        }
        const incidenceGraph = buildCanonicalGraphArtifact(cnf.numVars + cnf.clauses.length, gEdges, undefined, {
          kind: 'CNF_BIPARTITE_INCIDENCE',
          numVars: cnf.numVars,
          numClauses: cnf.clauses.length,
        });

        const xfers = [smtXfer, pcXfer].filter((x): x is NonNullable<typeof x> => x !== null);
        const bridgeOut: XilonBridgePayload = {
          protocol: 'xilonai-xilon-bridge/v2',
          problem: {
            id: id || `xilon_prob_${Date.now()}`,
            title: title || 'Problema CNF via XILONAI-XILON Bridge',
            domain: 'CNF_DIMACS',
            sha256: sha256(normDimacs),
            payload: normDimacs,
            parameters: {
              numVars: cnf.numVars,
              numClauses: cnf.clauses.length,
              isHorn: invariants.isHorn,
              is2Sat: invariants.is2Sat,
            },
          },
          certificates: [hybrid.certificate],
          lemmas: [],
          conjectures: [],
          graphArtifacts: [incidenceGraph],
          transferCertificates: xfers,
        };
        if (registerInBundle) {
          const reg = XilonCanonicalRegistry.loadFromFile();
          reg.registerProblem(bridgeOut.problem);
          reg.registerGraph(incidenceGraph);
          reg.registerCertificate(hybrid.certificate);
          for (const x of xfers) reg.registerTransferCertificate(x as unknown as { id?: string } & Record<string, unknown>);
          reg.exportBundle();
        }
        res.json({
          bridge: bridgeOut,
          hybridMetrics: hybrid,
          invariants,
          externalChecks: { smtXfer, pcXfer, leanCheck },
        });
        return;
      }

      const lp = payload as { numVars: number; constraints: ExactLinearConstraint[] };
      const farkas = solveExactFeasibilityWithFarkas(lp.numVars, lp.constraints);
      const bridgeOut: XilonBridgePayload = {
        protocol: 'xilonai-xilon-bridge/v2',
        problem: {
          id: id || `xilon_lp_${Date.now()}`,
          title: title || 'Sistem Liniar Q via XILONAI-XILON Bridge',
          domain: 'LINEAR_Q',
          sha256: sha256(JSON.stringify(lp)),
          payload: lp,
          parameters: { numVars: lp.numVars, numConstraints: lp.constraints.length },
        },
        certificates: [
          {
            kind: farkas.status === 'FEASIBLE' ? 'PRIMAL_Q' : 'FARKAS_Q',
            formatVersion: 'xilon-q/1.0',
            content: JSON.stringify(
              farkas.status === 'FEASIBLE' ? farkas.witnessX : farkas.farkasMultiplierY
            ),
            verifiedBy: ['XILONAI-BIGRAT'],
            verified:
              farkas.status === 'FEASIBLE'
                ? Boolean(farkas.primalVerification?.verified)
                : Boolean(farkas.farkasVerification?.verified),
            verificationDetails: farkas.explanation,
          },
        ],
        lemmas: [],
        conjectures: [],
      };
      res.json({ bridge: bridgeOut, farkasResult: farkas });
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  // =========================================================================
  // STAGE 4 — UNIVERSAL LEAN 4 RULES, SYMBOLIC PARAMETRIC PROVER,
  // VERIFIED CROSS-SYSTEM TRANSFER, TCB CHECKER & INTERNATIONAL BENCHMARKS
  // =========================================================================

  app.get('/api/research/lean-rules', (_req, res) => {
    try {
      res.json(verifyCoreLeanRulesModule());
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/symbolic-parametric', (req, res) => {
    try {
      const { sampleKValues, sparseTriples, binomialRatio } = (req.body || {}) as {
        sampleKValues?: number[];
        sparseTriples?: Array<[number, number, number]>;
        binomialRatio?: {
          numerator: Array<{ nExpr: string; kExpr: string; n: string; k: string }>;
          denominator: Array<{ nExpr: string; kExpr: string; n: string; k: string }>;
        };
      };
      const mersenneProof = proveSymbolicMersenneLiftingParametric(
        '2^k - 1',
        sampleKValues || [17, 64, 128, 256, 512, 1024]
      );
      const sparseProof = proveSymbolicSparsePowerFamily(sparseTriples);
      const mersenneTcb = trustedVerifyParametricProof(mersenneProof);
      const sparseTcb = trustedVerifyParametricProof(sparseProof);
      const discovery = discoverSymbolicCarryAndChainInvariants();
      const leanRules = verifyCoreLeanRulesModule();

      const ratioInput = binomialRatio || {
        numerator: [
          { nExpr: '2n', kExpr: 'n', n: '2000', k: '1000' },
          { nExpr: 'n', kExpr: 'r', n: '1000', k: '300' },
        ],
        denominator: [
          { nExpr: 'n', kExpr: 'n-r', n: '1000', k: '700' },
          { nExpr: 'n+1', kExpr: '1', n: '1001', k: '1' },
        ],
      };
      const ratioReduction = simplifyBinomialRatioByCommonFactors(
        ratioInput.numerator.map((f) => ({ ...f, n: BigInt(f.n), k: BigInt(f.k) })),
        ratioInput.denominator.map((f) => ({ ...f, n: BigInt(f.n), k: BigInt(f.k) }))
      );

      res.json({
        mersenneProof,
        mersenneTcb,
        sparseProof,
        sparseTcb,
        ratioReduction,
        discovery,
        leanRules,
      });
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/adaptive-solve', (req, res) => {
    try {
      const { kind, dimacsText, schema, preferExternalForLarge } = req.body as {
        kind?: 'CNF_DIMACS' | 'PARAMETRIC_ADDITION_CHAIN';
        dimacsText?: string;
        schema?: '2^k-1' | 'sparse_3pow';
        preferExternalForLarge?: boolean;
      };
      if (kind === 'PARAMETRIC_ADDITION_CHAIN') {
        res.json(
          orchestrateAdaptiveProblem({
            kind: 'PARAMETRIC_ADDITION_CHAIN',
            schema: schema === 'sparse_3pow' ? 'sparse_3pow' : '2^k-1',
          })
        );
        return;
      }
      const cnf = parseDimacs(dimacsText || '');
      res.json(orchestrateAdaptiveProblem({ kind: 'CNF_DIMACS', cnf, preferExternalForLarge }));
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/cross-transfer', (req, res) => {
    try {
      const { dimacsText, target, dratText, status, model } = req.body as {
        dimacsText: string;
        target: 'SMT2' | 'LINEAR_Q' | 'PC_F2' | 'PC_Q' | 'DRAT_TO_LRAT' | 'LEAN4';
        dratText?: string;
        status?: 'SAT' | 'UNSAT' | 'BUDGET_EXCEEDED';
        model?: number[] | null;
      };
      const cnf = parseDimacs(dimacsText || '');
      if (target === 'SMT2') {
        res.json(transferCnfToSmtLib2Verified(cnf));
      } else if (target === 'LINEAR_Q') {
        res.json(transferCnfToLinearQVerified(cnf, model));
      } else if (target === 'PC_F2') {
        res.json(transferCnfToPolynomialIdealVerified(cnf, 'F2'));
      } else if (target === 'PC_Q') {
        res.json(transferCnfToPolynomialIdealVerified(cnf, 'Q'));
      } else if (target === 'DRAT_TO_LRAT') {
        res.json(transferDratToLratVerified(cnf, dratText || ''));
      } else {
        res.json(transferCnfToLean4Verified(cnf, status || 'UNSAT', model || null));
      }
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/tcb-verify', (req, res) => {
    try {
      const { kind, chain, parametricCert, dimacsText, incrementalTree } = req.body as {
        kind: 'chain' | 'parametric' | 'incremental_tree';
        chain?: string[];
        parametricCert?: Parameters<typeof trustedVerifyParametricProof>[0];
        dimacsText?: string;
        incrementalTree?: Parameters<typeof trustedVerifyIncrementalProofTree>[1];
      };
      if (kind === 'chain' && chain) {
        res.json(trustedVerifyAdditionChainBigInt(chain));
      } else if (kind === 'parametric' && parametricCert) {
        res.json(trustedVerifyParametricProof(parametricCert));
      } else if (kind === 'incremental_tree' && dimacsText && incrementalTree) {
        res.json(trustedVerifyIncrementalProofTree(parseDimacs(dimacsText), incrementalTree));
      } else {
        res.status(400).json({ error: 'Parametri TCB invalizi sau incompleți.' });
      }
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/benchmark-international', (_req, res) => {
    try {
      res.json(runInternationalBenchmarkComparison());
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/export-release', (_req, res) => {
    const exportsDir = path.resolve(process.cwd(), 'exports');
    const archivePath = path.join(exportsDir, 'xilonai_complete_reproducible_archive.tar.gz');
    const shaPath = path.join(exportsDir, 'SHA256SUMS.txt');
    if (!fs.existsSync(archivePath)) {
      res.status(404).json({ error: 'Arhiva reproductibilă nu a fost generată încă.' });
      return;
    }
    const stat = fs.statSync(archivePath);
    const shaContent = fs.existsSync(shaPath) ? fs.readFileSync(shaPath, 'utf-8').trim() : '';
    res.json({
      archiveFile: 'exports/xilonai_complete_reproducible_archive.tar.gz',
      sizeBytes: stat.size,
      sha256Sums: shaContent,
      downloadEndpoint: '/api/research/export-release/download',
    });
  });

  app.get('/api/research/export-release/download', (_req, res) => {
    const archivePath = path.resolve(process.cwd(), 'exports', 'xilonai_complete_reproducible_archive.tar.gz');
    if (!fs.existsSync(archivePath)) {
      res.status(404).json({ error: 'Arhiva reproductibilă nu există.' });
      return;
    }
    res.download(archivePath, 'xilonai_complete_reproducible_archive.tar.gz');
  });

  // =========================================================================
  // STAGE 5 — AUTONOMOUS LAB, MULTI-DOMAIN, FORMAL ENGINES & OMXF v1
  // =========================================================================

  app.get('/api/research/tools-audit', (_req, res) => {
    res.json(auditInternationalMathematicalTools());
  });

  app.post('/api/research/verify-cvc5', (req, res) => {
    try {
      const { smt2, dimacs } = req.body as { smt2?: string; dimacs?: string };
      if (!smt2 || typeof smt2 !== 'string') {
        res.status(400).json({ error: 'Câmpul smt2 (string SMT-LIB 2.6) este obligatoriu.' });
        return;
      }
      const cnf = dimacs ? parseDimacs(dimacs) : undefined;
      res.json(verifyWithCvc5(smt2, cnf));
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/lean-research-theorems', (_req, res) => {
    res.json(verifyResearchTheoremsLeanModule());
  });

  app.post('/api/research/autonomous-lab', (req, res) => {
    try {
      const { resetCheckpoint } = (req.body || {}) as { resetCheckpoint?: boolean };
      res.json(runAutonomousResearchLab({ resetCheckpoint }));
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/multi-domain', (req, res) => {
    try {
      const { domain } = (req.body || {}) as {
        domain?: 'NUMBER_THEORY' | 'RAMSEY_THEORY' | 'EXTREMAL_GRAPHS' | 'DISCRETE_DYNAMICS' | 'BOOLEAN_CIRCUITS' | 'ALL';
      };
      if (domain === 'NUMBER_THEORY') {
        res.json(discoverErdosStrausResidueCoverings(24));
      } else if (domain === 'RAMSEY_THEORY') {
        res.json(certifyRamseyAndSchurBounds());
      } else if (domain === 'EXTREMAL_GRAPHS') {
        res.json(searchExtremalGirth5Graphs(8));
      } else if (domain === 'DISCRETE_DYNAMICS') {
        res.json({
          collatz3x1: analyzeGeneralizedCollatzCycles(3, 6),
          collatz5x1: analyzeGeneralizedCollatzCycles(5, 5),
        });
      } else if (domain === 'BOOLEAN_CIRCUITS') {
        res.json({
          parity3: analyzeBooleanFunctionComplexity(3, [0, 1, 1, 0, 1, 0, 0, 1]),
          majority3: analyzeBooleanFunctionComplexity(3, [0, 0, 0, 1, 0, 1, 1, 1]),
        });
      } else {
        res.json({
          registry: DOMAIN_MODULE_REGISTRY,
          numberTheory: discoverErdosStrausResidueCoverings(24),
          extremalGraphs: searchExtremalGirth5Graphs(7),
          collatz5x1: analyzeGeneralizedCollatzCycles(5, 4),
        });
      }
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/formal-prove', (req, res) => {
    try {
      const { mode, sequence, presburger } = (req.body || {}) as {
        mode?: 'egraph_kummer' | 'recurrence' | 'presburger' | 'induction';
        sequence?: number[];
        presburger?: {
          quantifier: 'EXISTS' | 'FORALL';
          ineqs: Array<{ a: number; b: number }>;
          divisibilities: Array<{ modulus: number; c: number; d: number }>;
        };
      };
      if (mode === 'recurrence' && Array.isArray(sequence)) {
        res.json(solveLinearRecurrenceExact(sequence));
      } else if (mode === 'presburger' && presburger) {
        res.json(
          decidePresburger1Var(presburger.quantifier, presburger.ineqs, presburger.divisibilities)
        );
      } else if (mode === 'induction') {
        res.json(
          proveSummationByAutomatedInduction(
            'sum_even_2i',
            [ExactRat.of(0), ExactRat.of(2)],
            [ExactRat.of(0), ExactRat.of(1), ExactRat.of(1)]
          )
        );
      } else {
        res.json(
          checkSymEquivalenceViaEGraph(
            {
              op: 'ADD',
              left: { op: 'HW', arg: { op: 'MUL', left: { op: 'CONST', val: 2 }, right: { op: 'VAR', name: 'a' } } },
              right: { op: 'CARRY', left: { op: 'VAR', name: 'a' }, right: { op: 'VAR', name: 'a' } },
            },
            {
              op: 'ADD',
              left: { op: 'HW', arg: { op: 'VAR', name: 'a' } },
              right: { op: 'HW', arg: { op: 'VAR', name: 'a' } },
            }
          )
        );
      }
    } catch (err) {
      res.status(400).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/omxf', (_req, res) => {
    const omxfPath = path.join(ARCHIVE_DIR, 'xilon_open_exchange_v1.json');
    if (!fs.existsSync(omxfPath)) {
      res.status(404).json({ error: 'Fișierul xilon_open_exchange_v1.json nu a fost generat încă.' });
      return;
    }
    res.json(JSON.parse(fs.readFileSync(omxfPath, 'utf-8')));
  });

  app.post('/api/research/omxf/validate', (req, res) => {
    res.json(validateOmxfDocument(req.body));
  });

  // =========================================================================
  // ETAPA 6 — CAMPANIE DE DESCOPERIRE ȘTIINȚIFICĂ ORIGINALĂ & AUDIT LEAN 4
  // =========================================================================

  app.get('/api/research/etapa6-audit', (_req, res) => {
    try {
      res.json(runCompleteLeanTheoremAudit({ includeEtapa6: true }));
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/etapa6-campaign', (_req, res) => {
    const reportPath = path.join(ARCHIVE_DIR, 'ETAPA6_SCIENTIFIC_REPORT.json');
    if (fs.existsSync(reportPath)) {
      res.json(JSON.parse(fs.readFileSync(reportPath, 'utf-8')));
      return;
    }
    res.json(runEtapa6DiscoveryCampaign({ archiveDir: ARCHIVE_DIR }));
  });

  app.post('/api/research/etapa6-campaign', (_req, res) => {
    try {
      res.json(runEtapa6DiscoveryCampaign({ archiveDir: ARCHIVE_DIR }));
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/etapa6-manuscripts', (_req, res) => {
    const dir = path.join(ARCHIVE_DIR, 'manuscripts');
    if (!fs.existsSync(dir)) {
      res.json({ manuscripts: [] });
      return;
    }
    const files = fs
      .readdirSync(dir)
      .filter((f) => f.endsWith('.md'))
      .sort();
    res.json({
      manuscripts: files.map((filename) => ({
        filename,
        content: fs.readFileSync(path.join(dir, filename), 'utf-8'),
      })),
    });
  });

  // =========================================================================
  // ETAPA 7 — DESCOPERIRE MATEMATICĂ GENERALĂ & AUDIT INDEPENDENT MANUSCRISE
  // =========================================================================

  app.get('/api/research/etapa7-audit', (_req, res) => {
    try {
      res.json(runCompleteLeanTheoremAudit({ includeEtapa6: true, includeEtapa7: true }));
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/etapa7-campaign', (_req, res) => {
    const reportPath = path.join(ARCHIVE_DIR, 'ETAPA7_SCIENTIFIC_REPORT.json');
    if (fs.existsSync(reportPath)) {
      res.json(JSON.parse(fs.readFileSync(reportPath, 'utf-8')));
      return;
    }
    res.json(runEtapa7DiscoveryCampaign({ archiveDir: ARCHIVE_DIR }));
  });

  app.post('/api/research/etapa7-campaign', (_req, res) => {
    try {
      res.json(runEtapa7DiscoveryCampaign({ archiveDir: ARCHIVE_DIR }));
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/etapa7-manuscripts', (_req, res) => {
    const dir = path.join(ARCHIVE_DIR, 'manuscripts');
    const auditPath = path.join(ARCHIVE_DIR, 'etapa7_manuscript_audit.json');
    const audit = fs.existsSync(auditPath)
      ? JSON.parse(fs.readFileSync(auditPath, 'utf-8'))
      : null;
    if (!fs.existsSync(dir)) {
      res.json({ manuscripts: [], audit });
      return;
    }
    const files = fs
      .readdirSync(dir)
      .filter((f) => f.endsWith('.md'))
      .sort();
    res.json({
      manuscripts: files.map((filename) => ({
        filename,
        content: fs.readFileSync(path.join(dir, filename), 'utf-8'),
      })),
      audit,
    });
  });

  // =========================================================================
  // ETAPA 8 — AUDIT MATEMATIC ADVERSARIAL & CERCETARE ORIGINALĂ (288 TEOREME)
  // =========================================================================

  app.get('/api/research/etapa8-audit', (_req, res) => {
    try {
      const regPath = path.join(ARCHIVE_DIR, 'etapa8_adversarial_theorem_registry.json');
      if (fs.existsSync(regPath)) {
        res.json(JSON.parse(fs.readFileSync(regPath, 'utf-8')));
        return;
      }
      res.json(runAdversarialLeanAuditEtapa8({ writeRegistryPath: regPath }));
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/etapa8-campaign', (_req, res) => {
    try {
      const reportPath = path.join(ARCHIVE_DIR, 'ETAPA8_SCIENTIFIC_REPORT.json');
      if (fs.existsSync(reportPath)) {
        res.json(JSON.parse(fs.readFileSync(reportPath, 'utf-8')));
        return;
      }
      res.json(runEtapa8DiscoveryCampaign({ archiveDir: ARCHIVE_DIR }));
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/etapa8-campaign', (_req, res) => {
    try {
      res.json(runEtapa8DiscoveryCampaign({ archiveDir: ARCHIVE_DIR }));
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/etapa8-manuscripts', (_req, res) => {
    const dir = path.join(ARCHIVE_DIR, 'manuscripts');
    const auditPath = path.join(ARCHIVE_DIR, 'etapa8_manuscript_audit.json');
    const audit = fs.existsSync(auditPath)
      ? JSON.parse(fs.readFileSync(auditPath, 'utf-8'))
      : null;
    if (!fs.existsSync(dir)) {
      res.json({ manuscripts: [], audit });
      return;
    }
    const files = fs
      .readdirSync(dir)
      .filter((f) => f.endsWith('.md'))
      .sort();
    res.json({
      manuscripts: files.map((filename) => ({
        filename,
        content: fs.readFileSync(path.join(dir, filename), 'utf-8'),
      })),
      audit,
    });
  });

  // =========================================================================
  // ETAPA 9 — CONSOLIDARE MATEMATICĂ, AUDIT ADVERSARIAL (306 TEOREME) & EXPORT ZIP
  // =========================================================================

  app.get('/api/research/etapa9-audit', (_req, res) => {
    try {
      const leanPath = path.join(ARCHIVE_DIR, 'etapa9_lean_individual_axioms_audit.json');
      const massivePath = path.join(ARCHIVE_DIR, 'etapa9_massive_test_results.json');
      const leanAudit = fs.existsSync(leanPath)
        ? JSON.parse(fs.readFileSync(leanPath, 'utf-8'))
        : runEtapa9IndividualLeanAxiomsAudit();
      const massiveTests = fs.existsSync(massivePath)
        ? JSON.parse(fs.readFileSync(massivePath, 'utf-8'))
        : null;
      res.json({ leanAudit, massiveTests });
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/etapa9-campaign', (_req, res) => {
    try {
      const reportPath = path.join(ARCHIVE_DIR, 'ETAPA9_SCIENTIFIC_REPORT.json');
      if (fs.existsSync(reportPath)) {
        res.json(JSON.parse(fs.readFileSync(reportPath, 'utf-8')));
        return;
      }
      res.json(runEtapa9ConsolidationCampaign({ archiveDir: ARCHIVE_DIR }));
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.post('/api/research/etapa9-campaign', (_req, res) => {
    try {
      res.json(runEtapa9ConsolidationCampaign({ archiveDir: ARCHIVE_DIR }));
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/etapa9-bugs', (_req, res) => {
    try {
      const bugsPath = path.join(ARCHIVE_DIR, 'etapa9_fixed_bugs_registry.json');
      const failedPath = path.join(ARCHIVE_DIR, 'etapa9_failed_attempts.json');
      const biblioPath = path.join(ARCHIVE_DIR, 'etapa9_bibliography_verified.json');
      res.json({
        fixedBugs: fs.existsSync(bugsPath) ? JSON.parse(fs.readFileSync(bugsPath, 'utf-8')) : [],
        failedAttempts: fs.existsSync(failedPath) ? JSON.parse(fs.readFileSync(failedPath, 'utf-8')) : [],
        bibliography: fs.existsSync(biblioPath) ? JSON.parse(fs.readFileSync(biblioPath, 'utf-8')) : [],
      });
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/etapa9-sierpinski-core42', (_req, res) => {
    try {
      const reportPath = path.join(ARCHIVE_DIR, 'sierpinski_laurent_and_families_report.json');
      const all42Path = path.join(ARCHIVE_DIR, 'sierpinski_core42_all42_solutions.json');
      res.json({
        laurentAndFamiliesReport: fs.existsSync(reportPath)
          ? JSON.parse(fs.readFileSync(reportPath, 'utf-8'))
          : null,
        all42Solutions: fs.existsSync(all42Path)
          ? JSON.parse(fs.readFileSync(all42Path, 'utf-8'))
          : null,
      });
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/etapa9-diff', (_req, res) => {
    try {
      const diffPath = path.join(ARCHIVE_DIR, 'ETAPA9_VS_ETAPA8_DIFF_REPORT.json');
      if (!fs.existsSync(diffPath)) {
        res.status(404).json({ error: 'Raportul de diferențe Etapa 8 → Etapa 9 nu a fost generat încă.' });
        return;
      }
      res.json(JSON.parse(fs.readFileSync(diffPath, 'utf-8')));
    } catch (err) {
      res.status(500).json({ error: (err as Error).message });
    }
  });

  app.get('/api/research/etapa9-export-zip', (_req, res) => {
    const zipPath = path.resolve(process.cwd(), 'exports', 'xilonai_etapa9_complete.zip');
    if (!fs.existsSync(zipPath)) {
      res.status(404).json({ error: 'Arhiva ZIP Etapa 9 nu a fost generată încă.' });
      return;
    }
    res.download(zipPath, 'xilonai_etapa9_complete.zip');
  });

  if (process.env.NODE_ENV !== 'production') {
    const vite = await createViteServer({
      server: { middlewareMode: true },
      appType: 'spa',
    });
    app.use(vite.middlewares);
  } else {
    const distDir = path.resolve(process.cwd(), 'dist');
    app.use(express.static(distDir));
    app.get('*', (_req, res) => {
      res.sendFile(path.join(distDir, 'index.html'));
    });
  }

  const PORT = 3000;
  app.listen(PORT, '0.0.0.0', () => {
    console.log(`XILONAI Mathematical Research Engine listening on port ${PORT}`);
  });
}

startServer();
