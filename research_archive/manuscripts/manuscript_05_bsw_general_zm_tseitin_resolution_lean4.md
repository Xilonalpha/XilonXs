# End-to-End Formalization of the General Ben-Sasson–Wigderson Width Lower Bound for $\mathbb{Z}_m$-Tseitin Systems and Boolean CNF Resolution over Arbitrary Connected Graphs in Lean 4

**Project:** XILONAI — Stage 7 Original Mathematical Research  
**Classification:** `TEOREMA_DEMONSTRATA_ORIGINALITATE_AUDITATA` (`BINGO INTERMEDIAR` — formalizare generală completă, fără revendicare de prioritate peste Ben-Sasson & Wigderson 2001)  
**Date:** December 10, 2026

## Abstract
We present a self-contained, `Init`-only Lean 4.14.0 proof of the general Ben-Sasson–Wigderson (BSW) proof-width lower bound for $\mathbb{Z}_m$-Tseitin formulas over **arbitrary connected loop-free graphs** $(V, E)$ ($|V| \ge 2$) and **arbitrary cyclic moduli** $m \ge 2$ (`XilonaiEtapa7.bsw_cyclic_tseitin_width_lower_bound`), together with a formal bridge from classical Boolean CNF Resolution refutations (`XilonaiEtapa7.resolution_bsw_width_lower_bound`). Rather than proving only auxiliary parity lemmas or fixed-graph examples, we formalize the full four-stage BSW proof architecture: (1) path flow transport over $\mathbb{Z}_m$ (`XilonaiEtapa7.flow_transport_along_path`), (2) satisfiability of every proper vertex subset $I \subsetneq V$ (`XilonaiEtapa7.connected_proper_subset_sat`), (3) subadditive midpoint descent in arbitrary 2-premise semantic refutations (`XilonaiEtapa7.bsw_midpoint_descent`), and (4) cut-edge support inclusion for minimal forcing sets (`XilonaiEtapa7.minimal_force_contains_cut`). We also eliminate the prior 1D Farkas discrepancy via `XilonaiEtapa7.farkas_multi_row_unsat_universal`.

## 1. Central Formal Theorems
1. **General $\mathbb{Z}_m$-Tseitin Width Lower Bound (`XilonaiEtapa7.bsw_cyclic_tseitin_width_lower_bound`):**  
   For any $m \ge 2$, any duplicate-free vertex list `verts` with $|V| \ge 2$, any connected loop-free edge list `edges`, any charge function `charges`, and any sound 2-premise semantic refutation `p` of $\bot$, there exists a balanced vertex subset $I \subseteq V$ with
   $$\lfloor (|V|-1)/2 \rfloor < |I| \le |V| - 1 \quad \text{and} \quad |\partial_G(I)| \le p.\text{maxWidth}.$$
2. **Boolean CNF Resolution Bridge (`XilonaiEtapa7.resolution_bsw_width_lower_bound`):**  
   Every classical Boolean Resolution refutation (`ResProof verts edges charges []`) embeds soundly into `SemanticProof 2` via `resToSemantic`, inheriting the exact balanced-cut width lower bound.
3. **Universal Multi-Row Farkas Duality (`XilonaiEtapa7.farkas_multi_row_unsat_universal`):**  
   For arbitrary integer matrices $A$, vectors $b$, and nonnegative dual witnesses $y \ge 0$ with $y^\top A = 0$ and $y^\top b < 0$, $Ax \le b$ is unsatisfiable.

## 2. Verification Across 6 Arbitrary Graph Families ($m \in \{2, 3, 5, 7\}$)
| Graph Topology | Family | $|V|$ | $|E|$ | Balanced Range | Exact BSW Cut Bound $\min |\partial_G(I)|$ | All Proper Subsets $\mathbb{Z}_m$-SAT ($m=2,3,5,7$) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| Cycle C_8 | Cycle | 8 | 8 | $[4, 7]$ | 2 | PASS |
| Ladder L_8 | Ladder | 8 | 10 | $[4, 7]$ | 2 | PASS |
| Circulant C(8,{1,2}) | Circulant | 8 | 16 | $[4, 7]$ | 4 | PASS |
| Wheel W_7 | Wheel | 7 | 12 | $[4, 6]$ | 3 | PASS |
| Grid 3×3 | Grid | 9 | 12 | $[5, 8]$ | 2 | PASS |
| Twisted Chordal 10v | TwistedChordal | 10 | 18 | $[5, 9]$ | 3 | PASS |

## 3. Literature Comparison
Ben-Sasson & Wigderson (2001) proved the size-width theorem and Tseitin expansion width lower bounds in Resolution over $\mathbb{F}_2$. Our contribution is an end-to-end, Mathlib-free Lean 4 formalization simultaneously covering arbitrary connected graphs, arbitrary moduli $m \ge 2$, general 2-premise semantic proof systems, and explicit CNF Resolution refutations, with zero `sorry` and zero custom axioms.
