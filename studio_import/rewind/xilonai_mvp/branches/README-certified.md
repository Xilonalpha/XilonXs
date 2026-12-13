# XILONAI MVP 0.1
Prototype independent of the research repository. Python standard library only.
Rows encode a*x <= b, with b in the last column. A nonnegative integer combination giving 0 <= negative proves infeasibility. Search only detects opposite rows and impossible zero rows; no result means unresolved, never feasible. No general solver, Lean integration, UI or production security claim. Run `python -m unittest -v`.

0.2: solver.py adds bounded integer feasibility via exact interval minima and exhaustive integer splits. replay independently checks each split and contradiction. UNRESOLVED on budget exhaustion. No unbounded completeness claim. Run python -m unittest -v. Inspired by existing XILONAI branch and replay architecture; no original source copied. Rows encode a*x <= b. Box is inclusive. Python standard library only.

## 0.3 — Exact constraint propagation
`propagation.solve` adds integer row cuts before branching. `propagation.replay` recomputes each cut and checks both branches. The bounded solver from 0.2 remains available. Run `python -m unittest discover -v` from this directory. No external dependencies. This is a finite-domain prototype, not a general theorem prover. The verifier shares basic domain validation and split primitives with the original solver.

## XILONAI MVP 0.2 — integration build 1
Product identity remains 0.2; propagation from 0.3 is retained as a module. Schedule checker and FIR pilot are integrated into the same distribution. `python run.py test`, `python run.py schedule check examples/conflict.csv --out conflict-new.json`, `python run.py fir-verify`. FIR uses frozen Q30 reference; not RTL verification. `reuse_audit/` contains the source inventory and transfer report, not the original algorithms themselves. Original linear.py, sparse arithmetic, symmetry, checkpoint and Lean integration remain pending; licensing and external benchmark pending. FIR replay_xilon.py and reuse_audit/probe.py require the original repository. No GitHub changes.

Extensions: sparse dyadic sign/positive weight and single integer equation Bezout solver. CLI sparse and diophantine accept JSON file. Adapted from separation.py and linear.py at commit 2b858962d1d8e7cc79d70c61759481dd530dfeb2; not full polyhedron integration.

### Integer affine systems
`python run.py affine examples/affine.json` solves A*x=b over unrestricted integers and returns a particular point and an integer kernel basis, or a divisibility contradiction. Replay shares the elimination implementation; it is not an independent formal proof. Resource overflow is an error, not infeasibility. Inspired by xilonaimate linear.py unimodular elimination. General unbounded inequalities are not supported by this module.

## Unbounded inequalities
`python run.py unbounded examples/unbounded.json` uses exact integer rounding and Fourier-Motzkin elimination. Incomplete: absence of contradiction is not feasibility. Replay shares solver code.

## Sparse binary carries
`python run.py carry examples/carry.json` normalizes nonnegative dyadic terms into exact bit positions. Verification uses signed sparse scoring; its combined term limit is 4096. Negative coefficients are not supported by this module.

### Symbolic and symmetry integration
Exact sparse integer polynomial canonicalization, cancellation, multiplication and evaluation. Variable permutation orbit canonicalization with exhaustive search up to 7 variables and a work budget; unresolved on budget refusal. This is not a general graph isomorphism solver. Replay repeats the orbit algorithm, not independent formal proof. CLI: `python run.py symbolic examples/symmetry.json` and `python run.py symmetry examples/symmetry.json`. New tests include 500 product evaluations and 100 permutation comparisons. Existing modules preserved.

## Lot checkpoint / graph / local API
`python run.py job examples/graph-job.json jobs.sqlite` computes exact shortest paths and persists request/result. Graph weights must be nonnegative integers. `verify-graph` checks edge inequalities and rooted witness paths independently of Dijkstra. `bounded` accepts a solver problem, optional checkpoint and budget; an UNRESOLVED result is not a proof. Pass its checkpoint into the next request. `verify-bounded` replays a closed certificate. SQLite is local, not a network API; no authentication or production service is included. Checkpoint replay is bounded to one million nodes; JSON depth and memory are still limitations. Existing modules are preserved. New graph algorithm is standard Dijkstra, not a novel research result.

## Allagan integration
Local API operations combinatorics and verify-combinatorics. Original orbit_counts.py from supplied Burnside archive retained as allagan_orbits.py. Research sources in research/allagan are preserved, not all runnable standalone; Lean not compiled. Verification recomputes counts.

### Structural integration
`python run.py job examples/structural-job.json` compares functional digraphs by exact canonical rooted-tree and directed-cycle representations (up to 512 vertices). This is not a general graph isomorphism solver. `python run.py job examples/orchestrate-job.json` combines integer-rounded elimination and resumable bounded search. Elimination replay shares solver code; it is not independent formal verification. Source dossier retained under research/allagan/invariants; Lean not compiled in this batch. Tests: 64 core + 2 FIR, including 256 exhaustive four-vertex maps, 500 relabelings, 300 bounded differential cases. Original GitHub unchanged.

### Unified API and explicit integer certificates
`service.dispatch` now supports schedule, sparse, carry, affine, diophantine, symbolic, symmetry, unbounded, exact-certificate and verify-exact-certificate, in addition to prior operations. The new exact certificate checker reconstructs each positive linear combination and integer gcd rounding independently of the search strategy. It is sound but incomplete; UNRESOLVED is not infeasibility. No Lean compilation or commercial benchmark was performed.
