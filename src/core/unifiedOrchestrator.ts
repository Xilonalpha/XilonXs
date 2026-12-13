import { orchestrateAdaptiveProblem } from './adaptiveOrchestrator';
import { runStudioOperation } from './studioBridge';

export type UnifiedProblem =
  | Parameters<typeof orchestrateAdaptiveProblem>[0]
  | { kind: 'STUDIO'; request: unknown };

export type UnifiedResult =
  | { engine: 'XILONXS'; result: ReturnType<typeof orchestrateAdaptiveProblem> }
  | { engine: 'STUDIO_PRODUCTION'; result: ReturnType<typeof runStudioOperation>; verification: 'NOT_INDEPENDENTLY_ESTABLISHED' }
  | { engine: 'NONE'; reason: string };

export function orchestrateUnifiedProblem(input: UnifiedProblem): UnifiedResult {
  if (!input || typeof input !== 'object') return {engine:'NONE',reason:'Invalid input'};
  switch(input.kind) {
    case 'CNF_DIMACS':
    case 'PARAMETRIC_ADDITION_CHAIN':
      return {engine:'XILONXS',result:orchestrateAdaptiveProblem(input)};
    case 'STUDIO':
      return {engine:'STUDIO_PRODUCTION',result:runStudioOperation(input.request),verification:'NOT_INDEPENDENTLY_ESTABLISHED'};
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
