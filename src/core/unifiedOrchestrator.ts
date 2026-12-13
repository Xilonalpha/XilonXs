import { orchestrateAdaptiveProblem } from './adaptiveOrchestrator';
import { runRewind } from './rewindBridge';
import { runStudioOperation } from './studioBridge';
import { verifyIntegerCertificate } from './integerCertificateVerifier';

export type UnifiedProblem =
  | Parameters<typeof orchestrateAdaptiveProblem>[0]
  | { kind: 'STUDIO'; request: unknown }
  | { kind: 'REWIND'; mode: 'rewind' | 'rewind-replay'; request: unknown };

export type UnifiedResult =
  | { engine: 'XILONXS'; result: ReturnType<typeof orchestrateAdaptiveProblem> }
  | { engine: 'STUDIO_PRODUCTION'; result: ReturnType<typeof runStudioOperation>; verification: 'NOT_INDEPENDENTLY_ESTABLISHED' | 'INTEGER_CERTIFICATE_REPLAYED' | 'INTEGER_CERTIFICATE_NOT_ACCEPTED' }
  | { engine: 'STUDIO_REWIND'; result: ReturnType<typeof runRewind>; verification: 'NOT_INDEPENDENTLY_ESTABLISHED' }
  | { engine: 'NONE'; reason: string };

export function orchestrateUnifiedProblem(input: UnifiedProblem): UnifiedResult {
  if (!input || typeof input !== 'object') return {engine:'NONE',reason:'Invalid input'};
  switch(input.kind) {
    case 'CNF_DIMACS':
    case 'PARAMETRIC_ADDITION_CHAIN':
      return {engine:'XILONXS',result:orchestrateAdaptiveProblem(input)};
    case 'REWIND':
      return {engine:'STUDIO_REWIND',result:runRewind(input.mode,input.request),verification:'NOT_INDEPENDENTLY_ESTABLISHED'};
    case 'STUDIO': {
      const result = runStudioOperation(input.request);
      let verification: 'NOT_INDEPENDENTLY_ESTABLISHED' | 'INTEGER_CERTIFICATE_REPLAYED' | 'INTEGER_CERTIFICATE_NOT_ACCEPTED' = 'NOT_INDEPENDENTLY_ESTABLISHED';
      if(result.status==='COMPLETED'){
        const req=input.request as {operation:string;problem:{matrix:unknown;rhs:unknown;dimension:number}};
        if(req.operation==='exact-certificate'){
          const out=JSON.parse(result.result);
          if(out?.status==='CERTIFIED_INFEASIBLE'){
            verification=verifyIntegerCertificate(req.problem.matrix,req.problem.rhs,req.problem.dimension,out.certificate)
              ? 'INTEGER_CERTIFICATE_REPLAYED' : 'INTEGER_CERTIFICATE_NOT_ACCEPTED';
          }
        }
      }
      return {engine:'STUDIO_PRODUCTION',result,verification};
    }
    default:
      return {engine:'NONE',reason:'Unsupported problem kind'};
  }
}

import { UnifiedRunRegistry } from './unifiedRunRegistry';

export function orchestrateAndRecord(input: UnifiedProblem, registry = new UnifiedRunRegistry()) {
  const requestJson = JSON.stringify(input, (_key, value) => {
    if (typeof value === 'number' && (!Number.isFinite(value) || (Number.isInteger(value) && !Number.isSafeInteger(value)))) throw new Error('Unsafe numeric input');
    return value;
  });
  const result = orchestrateUnifiedProblem(input);
  if (result.engine === 'NONE') return {result, runId: null};
  const resultJson = JSON.stringify(result);
  const runId = registry.record(result.engine, requestJson, resultJson);
  return {result, runId};
}
