import { verifyCompactSaturation } from './compactResolutionVerifier';
import { exactResolutionWidth } from './exactResolutionWidth';
import { verifyResolutionTrace } from './resolutionTraceVerifier';
import { verifyWidthLowerBound } from './resolutionLowerBound';

export function certifiedResolutionSearch(
  input: number[][],
  maxWidth: number,
  maxClauses = 2000,
  maxPairs = 100000
) {
  if (!Number.isSafeInteger(maxWidth) || maxWidth < 0)
    throw new Error('Invalid maximum width');

  if (!input.every(c => c.every(
    x => Number.isSafeInteger(x) && x !== 0
  ))) throw new Error('Invalid input literal');

  let lowerBound = 0;
  const trials = [];

  for (let width = 0; width <= maxWidth; width++) {
    const r = exactResolutionWidth(
      input, width, maxClauses, maxPairs
    );

    trials.push(r);

    if (r.status === 'UNKNOWN') {
      return {
        status: 'UNKNOWN',
        minimumWidth: null,
        lowerBound,
        trials
      };
    }

    if (r.status === 'REFUTED') {
      const valid = verifyResolutionTrace(
        input, r.trace ?? [], width
      );

      const exact = valid && lowerBound === width;

      return {
        status: exact
          ? 'CERTIFIED_EXACT_MINIMUM'
          : 'INVALID_CERTIFICATE',
        minimumWidth: exact ? width : null,
        lowerBound,
        upperBound: valid ? width : null,
        trials
      };
    }

    const certificate = r.saturationCertificate;

    if (certificate === null) {
      return {
        status: 'INVALID_CERTIFICATE',
        minimumWidth: null,
        lowerBound,
        trials
      };
    }

    const verifier =
      process.env.XILON_SUBSUMPTION === '1'
        ? verifyCompactSaturation
        : verifyWidthLowerBound;

    const audit = verifier(
      input, certificate, width, maxPairs
    );

    if (!audit.verified) {
      return {
        status: audit.status === 'UNKNOWN'
          ? 'UNKNOWN'
          : 'INVALID_CERTIFICATE',
        minimumWidth: null,
        lowerBound,
        trials
      };
    }

    lowerBound = width + 1;
  }

  return {
    status: 'CERTIFIED_LOWER_BOUND',
    minimumWidth: null,
    lowerBound,
    trials
  };
}
