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
