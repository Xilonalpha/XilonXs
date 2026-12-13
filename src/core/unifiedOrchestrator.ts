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
