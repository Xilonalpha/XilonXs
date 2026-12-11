import type { DimacsCnf } from './cdclSolver';

/**
 * Pigeonhole Principle PHP_n^{n+1}:
 * n+1 pigeons in n holes. Known exponential lower bound 2^{\Omega(n)} in General Resolution (Haken 1985),
 * but polynomial O(n^3) in Cutting Planes and Frege systems.
 */
export function generatePigeonholeCnf(nHoles: number): DimacsCnf {
  const pigeons = nHoles + 1;
  const numVars = pigeons * nHoles;
  const varId = (p: number, h: number) => p * nHoles + h + 1; // 0-indexed p, h -> 1-indexed var
  const clauses: number[][] = [];

  // Every pigeon p must be in at least one hole
  for (let p = 0; p < pigeons; p++) {
    const cl: number[] = [];
    for (let h = 0; h < nHoles; h++) {
      cl.push(varId(p, h));
    }
    clauses.push(cl);
  }

  // No hole h can contain two distinct pigeons p1 < p2
  for (let h = 0; h < nHoles; h++) {
    for (let p1 = 0; p1 < pigeons; p1++) {
      for (let p2 = p1 + 1; p2 < pigeons; p2++) {
        clauses.push([-varId(p1, h), -varId(p2, h)]);
      }
    }
  }

  return {
    numVars,
    clauses,
    comments: [
      `XILONAI Benchmark: Principiul Cutiei PHP_${nHoles}^{${pigeons}}`,
      `Formula este garantat UNSAT (limita inferioară Haken 1985 în Rezoluție generală: 2^Ω(n)).`,
    ],
    parseWarnings: [],
  };
}

export type TseitinTopology = 'circulant' | 'ladder' | 'twisted';

/**
 * Tseitin Formula on 3-regular graphs with configurable topology:
 * - 'circulant': cycle + opposite chords (high diameter-to-cut coupling)
 * - 'ladder': 2 x k ladder graph (bounded treewidth <= 3)
 * - 'twisted': twisted Moebius-like chordal 3-regular graph (higher expansion)
 */
export function generateTseitinCnf(
  numVertices: number,
  unsatParity = true,
  topology: TseitinTopology = 'circulant'
): { cnf: DimacsCnf; edges: Array<[number, number]>; charges: number[]; topology: TseitinTopology } {
  const n = Math.max(4, numVertices % 2 === 0 ? numVertices : numVertices + 1);
  const edges: Array<[number, number]> = [];
  const adj: number[][] = Array.from({ length: n }, () => []);

  const addEdge = (u: number, v: number) => {
    const idx = edges.length;
    edges.push([u, v]);
    adj[u].push(idx);
    adj[v].push(idx);
  };

  if (topology === 'ladder') {
    const k = n / 2;
    for (let i = 0; i < k; i++) {
      // Top rail, bottom rail, and vertical rungs (cyclic wrap at ends to keep 3-regularity)
      addEdge(i, (i + 1) % k);
      addEdge(k + i, k + ((i + 1) % k));
      addEdge(i, k + i);
    }
  } else if (topology === 'twisted') {
    for (let i = 0; i < n; i++) {
      addEdge(i, (i + 1) % n);
    }
    // Strictly 3-regular alternating-chord graph: pair even i -> (i + offset) % n where offset is odd >= 3
    const half = n / 2;
    const offset = half % 2 === 1 ? half : Math.max(3, half - 1);
    for (let i = 0; i < n; i += 2) {
      addEdge(i, (i + offset) % n);
    }
  } else {
    for (let i = 0; i < n; i++) {
      addEdge(i, (i + 1) % n);
    }
    for (let i = 0; i < n / 2; i++) {
      addEdge(i, i + n / 2);
    }
  }

  const charges = Array(n).fill(0);
  if (unsatParity) {
    charges[0] = 1;
  }

  const clauses: number[][] = [];
  for (let v = 0; v < n; v++) {
    const incident = adj[v];
    const d = incident.length;
    const targetParity = charges[v];
    for (let mask = 0; mask < 1 << d; mask++) {
      let parity = 0;
      for (let b = 0; b < d; b++) {
        parity ^= (mask >> b) & 1;
      }
      if (parity !== targetParity) {
        const cl: number[] = [];
        for (let b = 0; b < d; b++) {
          const edgeVar = incident[b] + 1;
          const bit = (mask >> b) & 1;
          cl.push(bit === 1 ? -edgeVar : edgeVar);
        }
        clauses.push(cl);
      }
    }
  }

  return {
    cnf: {
      numVars: edges.length,
      clauses,
      comments: [
        `XILONAI Benchmark: Formulă Tseitin (${topology}) pe graf cu ${n} vârfuri (${edges.length} muchii)`,
        unsatParity
          ? 'Suma sarcinilor = 1 (mod 2) => UNSAT prin paritate, verificabil algebric în O(n³) peste F₂.'
          : 'Suma sarcinilor = 0 (mod 2) => SAT.',
      ],
      parseWarnings: [],
    },
    edges,
    charges,
    topology,
  };
}

/**
 * Exact F_2 Gaussian Elimination Solver for Tseitin parity equations:
 * Demonstrates algebraic proof system power vs CDCL Resolution!
 */
export function solveTseitinOverF2(
  numEdges: number,
  edges: Array<[number, number]>,
  charges: number[]
): { consistent: boolean; rank: number; ops: number; contradictionRow: number | null } {
  const n = charges.length;
  const rows: number[][] = [];
  for (let v = 0; v < n; v++) {
    const row = Array(numEdges + 1).fill(0);
    edges.forEach(([a, b], eIdx) => {
      if (a === v || b === v) row[eIdx] = 1;
    });
    row[numEdges] = charges[v] & 1;
    rows.push(row);
  }

  let pivotRow = 0;
  let ops = 0;
  for (let col = 0; col < numEdges && pivotRow < n; col++) {
    let sel = -1;
    for (let r = pivotRow; r < n; r++) {
      if (rows[r][col] === 1) {
        sel = r;
        break;
      }
    }
    if (sel === -1) continue;
    [rows[pivotRow], rows[sel]] = [rows[sel], rows[pivotRow]];

    for (let r = 0; r < n; r++) {
      if (r !== pivotRow && rows[r][col] === 1) {
        for (let c = col; c <= numEdges; c++) {
          rows[r][c] ^= rows[pivotRow][c];
          ops++;
        }
      }
    }
    pivotRow++;
  }

  // Check for [0 ... 0 | 1] contradiction row
  for (let r = 0; r < n; r++) {
    const allZero = rows[r].slice(0, numEdges).every((x) => x === 0);
    if (allZero && rows[r][numEdges] === 1) {
      return { consistent: false, rank: pivotRow, ops, contradictionRow: r + 1 };
    }
  }

  return { consistent: true, rank: pivotRow, ops, contradictionRow: null };
}

/**
 * Graph k-Coloring to DIMACS CNF encoder
 */
export function generateGraphColoringCnf(
  numNodes: number,
  edges: Array<[number, number]>,
  kColors: number,
  label = 'Graf personalizat'
): DimacsCnf {
  const varId = (u: number, c: number) => u * kColors + c + 1;
  const clauses: number[][] = [];

  // At least one color per vertex
  for (let u = 0; u < numNodes; u++) {
    const cl: number[] = [];
    for (let c = 0; c < kColors; c++) cl.push(varId(u, c));
    clauses.push(cl);

    // At most one color per vertex
    for (let c1 = 0; c1 < kColors; c1++) {
      for (let c2 = c1 + 1; c2 < kColors; c2++) {
        clauses.push([-varId(u, c1), -varId(u, c2)]);
      }
    }
  }

  // Adjacent vertices have different colors
  for (const [u, v] of edges) {
    for (let c = 0; c < kColors; c++) {
      clauses.push([-varId(u, c), -varId(v, c)]);
    }
  }

  return {
    numVars: numNodes * kColors,
    clauses,
    comments: [
      `XILONAI Encoding: ${kColors}-Colorare pentru ${label} (${numNodes} vârfuri, ${edges.length} muchii)`,
    ],
    parseWarnings: [],
  };
}

/**
 * Real Exhaustive Combinatorial Search on Small Graphs (n <= 7):
 * Searches for extremal counterexamples: e.g., triangle-free (K_3-free) graphs
 * that are NOT 3-colorable, or computes exact chromatic / independence bounds!
 */
export interface GraphCounterexampleResult {
  nVertices: number;
  graphsInspected: number;
  triangleFreeCount: number;
  non3ColorableTriangleFreeCount: number;
  smallestWitnessEdges: Array<[number, number]> | null;
  conclusion: string;
  elapsedMs: number;
}

export function searchTriangleFreeNon3Colorable(nVertices: number): GraphCounterexampleResult {
  const t0 = performance.now();
  const n = Math.min(7, Math.max(4, nVertices));
  const pairs: Array<[number, number]> = [];
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      pairs.push([i, j]);
    }
  }

  const m = pairs.length;
  // For n=7, m=21 => 2^21 is large; cap cleanly or use pruning search over triangle-free adjacency masks!
  // Using exact backtracking over edge additions with instant K_3 pruning is exponentially faster and 100% exact!
  const adjMask = new Int32Array(n);
  let graphsInspected = 0;
  let triangleFreeCount = 0;
  let non3ColorableTriangleFreeCount = 0;
  let smallestWitnessEdges: Array<[number, number]> | null = null;
  let minWitnessEdgeCount = Infinity;

  const is3Colorable = (): boolean => {
    const colors = new Int8Array(n).fill(-1);
    const dfs = (u: number): boolean => {
      if (u === n) return true;
      for (let c = 0; c < 3; c++) {
        let ok = true;
        for (let v = 0; v < u; v++) {
          if (((adjMask[u] >> v) & 1) && colors[v] === c) {
            ok = false;
            break;
          }
        }
        if (ok) {
          colors[u] = c;
          if (dfs(u + 1)) return true;
          colors[u] = -1;
        }
      }
      return false;
    };
    return dfs(0);
  };

  // Pruned DFS generating all labeled K_3-free graphs up to n<=7 (capped at 60,000 inspections for responsiveness)
  const MAX_INSPECT = 60000;
  let currentEdgeCount = 0;

  const search = (idx: number) => {
    if (graphsInspected >= MAX_INSPECT) return;
    if (idx === m) {
      graphsInspected++;
      triangleFreeCount++;
      // Quick degree-2 filter: every minimal non-3-colorable graph has min degree >= 3
      let minDeg = n;
      for (let v = 0; v < n; v++) {
        let deg = 0;
        for (let u = 0; u < n; u++) if ((adjMask[v] >> u) & 1) deg++;
        if (deg < minDeg) minDeg = deg;
      }
      if (minDeg >= 3 && !is3Colorable()) {
        non3ColorableTriangleFreeCount++;
        if (currentEdgeCount < minWitnessEdgeCount) {
          minWitnessEdgeCount = currentEdgeCount;
          const witness: Array<[number, number]> = [];
          for (let i = 0; i < n; i++) {
            for (let j = i + 1; j < n; j++) {
              if ((adjMask[i] >> j) & 1) witness.push([i, j]);
            }
          }
          smallestWitnessEdges = witness;
        }
      }
      return;
    }

    const [u, v] = pairs[idx];
    // Branch 1: omit edge (u, v)
    search(idx + 1);

    // Branch 2: include edge (u, v) ONLY if u and v share no common neighbor (keeps graph triangle-free!)
    if ((adjMask[u] & adjMask[v]) === 0 && graphsInspected < MAX_INSPECT) {
      adjMask[u] |= 1 << v;
      adjMask[v] |= 1 << u;
      currentEdgeCount++;
      search(idx + 1);
      currentEdgeCount--;
      adjMask[u] &= ~(1 << v);
      adjMask[v] &= ~(1 << u);
    }
  };

  search(0);

  const conclusion =
    smallestWitnessEdges !== null
      ? `Contraexemplu descoperit la n = ${n}: graf fără triunghiuri cu ${minWitnessEdgeCount} muchii și χ(G) ≥ 4.`
      : graphsInspected >= MAX_INSPECT
        ? `Căutarea parțială (${graphsInspected.toLocaleString('ro-RO')} grafuri fără K₃ inspectate) nu a găsit un contraexemplu în bugetul curent; Teorema lui Grötzsch (1959) arată că orice graf planar fără triunghiuri este 3-colorabil, iar cel mai mic graf ne-3-colorabil fără triunghiuri este Mycielskianul M₄ (n = 11).`
        : `Rezultat negativ demonstrat exhaustiv pentru n = ${n}: toate cele ${triangleFreeCount.toLocaleString('ro-RO')} grafuri fără triunghiuri sunt 3-colorabile (consistent cu minimul teoretic n = 11, graful Grötzsch).`;

  return {
    nVertices: n,
    graphsInspected,
    triangleFreeCount,
    non3ColorableTriangleFreeCount,
    smallestWitnessEdges,
    conclusion,
    elapsedMs: performance.now() - t0,
  };
}
