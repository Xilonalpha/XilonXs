export type EpistemicStatus =
  | 'CONJECTURE'
  | 'EXPERIMENTALLY_SUPPORTED'
  | 'PROOF_CANDIDATE'
  | 'INTERNALLY_VERIFIED'
  | 'EXTERNALLY_VERIFIED'
  | 'FORMALLY_VERIFIED'
  | 'INVALID'
  | 'UNKNOWN';

export interface EpistemicEvidence {
  finiteSamplesTested?: number;
  counterexamplesFound?: number;
  hasStructuredProofArtifact?: boolean;
  internalVerifierExecuted?: boolean;
  internalVerifierPassed?: boolean;
  externalVerifiersExecuted?: string[];
  externalVerifiersPassed?: boolean;
  lean4CompiledCleanly?: boolean;
  lean4ZeroSorryAndStandardAxioms?: boolean;
  lean4TheoremRef?: string | null;
  verificationIncompleteOrBudgetExceeded?: boolean;
}

export function deriveEpistemicStatus(
  e: EpistemicEvidence
): EpistemicStatus {
  if ((e.counterexamplesFound ?? 0) > 0)
    return 'INVALID';

  if (e.verificationIncompleteOrBudgetExceeded)
    return 'UNKNOWN';

  if (
    e.lean4CompiledCleanly === true &&
    e.lean4ZeroSorryAndStandardAxioms === true &&
    e.lean4TheoremRef?.trim()
  ) return 'FORMALLY_VERIFIED';

  if (
    (e.externalVerifiersExecuted?.length ?? 0) > 0 &&
    e.externalVerifiersPassed === true
  ) return 'EXTERNALLY_VERIFIED';

  if (
    e.internalVerifierExecuted === true &&
    e.internalVerifierPassed === true
  ) return 'INTERNALLY_VERIFIED';

  if (e.hasStructuredProofArtifact)
    return 'PROOF_CANDIDATE';

  if ((e.finiteSamplesTested ?? 0) > 0)
    return 'EXPERIMENTALLY_SUPPORTED';

  return 'CONJECTURE';
}

export function isEpistemicallyVerified(
  status: EpistemicStatus
): boolean {
  return [
    'INTERNALLY_VERIFIED',
    'EXTERNALLY_VERIFIED',
    'FORMALLY_VERIFIED'
  ].includes(status);
}

export function promoteEpistemicStatus(
  current: EpistemicStatus,
  target: EpistemicStatus,
  evidence: EpistemicEvidence
): {
  allowed: boolean;
  resultingStatus: EpistemicStatus;
} {
  const derived = deriveEpistemicStatus(evidence);

  if (derived === 'INVALID' || current === 'INVALID')
    return {
      allowed: false,
      resultingStatus: 'INVALID'
    };

  if (derived === 'UNKNOWN')
    return {
      allowed: false,
      resultingStatus: 'UNKNOWN'
    };

  const allowed = derived === target;

  return {
    allowed,
    resultingStatus: allowed ? target : current
  };
}
