import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';

import {
  certifiedResolutionSearch
} from '../src/core/certifiedResolutionEngine';

import {
  generatePigeonholeCnf,
  generateTseitinCnf,
  solveTseitinOverF2
} from '../src/engine/combinatorialGenerators';

import {
  solveAndVerifyExternalSat
} from '../src/core/externalVerifiers';

import type {
  DimacsCnf
} from '../src/engine/cdclSolver';

const outDir = path.resolve(
  'research_archive',
  'etapa10_certified_resolution'
);

fs.mkdirSync(outDir, { recursive: true });

const results: unknown[] = [];

function experiment(
  name: string,
  cnf: DimacsCnf,
  expected: 'SAT' | 'UNSAT',
  algebraicConsistency?: boolean
) {
  console.log('\nEXPERIMENT:', name);

  const start = performance.now();

  const result = certifiedResolutionSearch(
    cnf.clauses,
    Number(process.env.XILON_MAX_WIDTH ?? 6),
    Number(process.env.XILON_MAX_CLAUSES ?? 1500),
    Number(process.env.XILON_MAX_PAIRS ?? 150000)
  );

  const external = solveAndVerifyExternalSat(
    'cadical',
    cnf
  );

  const externalConfirmed =
    external.mathematicallyVerified &&
    external.solverStatus === expected;

  const contradiction =
    (
      external.mathematicallyVerified &&
      external.solverStatus !== expected
    ) ||
    (
      expected === 'SAT' &&
      result.status === 'CERTIFIED_EXACT_MINIMUM'
    ) ||
    (
      algebraicConsistency !== undefined &&
      algebraicConsistency !== (expected === 'SAT')
    );

  const record = {
    name,
    expected,
    variables: cnf.numVars,
    clauses: cnf.clauses.length,
    formulaSha256: crypto
      .createHash('sha256')
      .update(JSON.stringify(cnf))
      .digest('hex'),
    resolution: result,
    external,
    externalConfirmed,
    algebraicConsistency,
    contradiction,
    elapsedMs: performance.now() - start
  };

  fs.writeFileSync(
    path.join(outDir, name + '.json'),
    JSON.stringify({ cnf, ...record }, null, 2)
  );

  results.push({
    name,
    expected,
    variables: cnf.numVars,
    clauses: cnf.clauses.length,
    status: result.status,
    minimumWidth: result.minimumWidth,
    lowerBound: result.lowerBound,
    externalConfirmed,
    contradiction,
    elapsedMs: record.elapsedMs
  });

  console.log(JSON.stringify(
    results[results.length - 1],
    null,
    2
  ));

  if (contradiction) {
    throw new Error(
      'Mathematical inconsistency: ' + name
    );
  }
}

for (const n of [1, 2, 3, 4]) {
  experiment(
    `PHP_${n}`,
    generatePigeonholeCnf(n),
    'UNSAT'
  );
}

for (const n of [4, 6, 8, 10]) {
  for (const topology of [
    'circulant',
    'ladder',
    'twisted'
  ] as const) {
    for (const unsat of [true, false]) {
      const t = generateTseitinCnf(
        n, unsat, topology
      );

      const algebraic = solveTseitinOverF2(
        t.cnf.numVars,
        t.edges,
        t.charges
      );

      experiment(
        `Tseitin_${topology}_${n}_${unsat ? 'UNSAT' : 'SAT'}`,
        t.cnf,
        unsat ? 'UNSAT' : 'SAT',
        algebraic.consistent
      );
    }
  }
}

fs.writeFileSync(
  path.join(outDir, 'summary.json'),
  JSON.stringify(results, null, 2)
);

console.table(results);

console.log(
  'Experiments completed:', results.length
);
