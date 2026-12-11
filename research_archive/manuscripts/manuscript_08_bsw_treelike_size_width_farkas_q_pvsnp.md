# Pure-Init Lean 4 Formalization of the Ben-Sasson–Wigderson Tree-Like Resolution Size–Width Lower Bound, Constructive 1D Rational Farkas Alternative, and Seven-Verifier Proof-System Separation Study

**Project:** XILONAI — Stage 8 Proof Complexity & Formal Verification  
**Classification:** `FORMALIZARE_INDEPENDENTA` / `REPRODUS_INDEPENDENT` (`BINGO INTERMEDIAR` — NU revendică `BINGO MONDIAL` și NU revendică demonstrarea $P \neq NP$)  
**Date:** December 10, 2026

## Abstract
We strengthen the proof-complexity and linear-duality foundations of XILONAI by formalizing two central classical theorems in pure-`Init` Lean 4.14.0 (zero Mathlib, zero `sorry`, zero custom axioms): (1) the **Ben-Sasson–Wigderson (2001) Tree-Like Resolution Size–Width Lower Bound** (`XilonaiEtapa8.bsw_treelike_size_width_lower_bound`: $2^{W - w_0} \le 2 \cdot \text{leaves}(p)$), closing the width-only gap of Stage 7 for tree-like refutations, and (2) **Multi-Row Exact Rational $\mathbb{Q}$ Farkas Certificate Soundness** (`XilonaiEtapa8.farkas_rational_certificate_soundness`) paired with the **Full Constructive 1D Farkas Lemma of the Alternative over $\mathbb{Q}$** (`XilonaiEtapa8.farkas_1d_complete_alternative_Q`, proving both soundness and explicit construction of a nonnegative dual witness $y \ge 0$). We pair these formalizations with a 7-verifier empirical separation study across Tseitin, Pigeonhole Principle, and Graph Coloring benchmarks (CaDiCaL + `drat-trim` + C++17, Kissat, LRAT/`lrat-check`, Gaussian Elimination $\mathbb{F}_2$, Cutting Planes $\mathbb{Q}$ / Python `fractions.Fraction`, Z3 4.8.12, and cvc5 1.5.0 `--check-proofs`), explicitly contextualized against the three barriers to $P$ vs $NP$: **Relativization** (Baker–Gill–Solovay 1975), **Natural Proofs** (Razborov–Rudich 1997), and **Algebrization** (Aaronson–Wigderson 2009).

## 1. Central Formal Theorems & Explicit Scope Boundaries
1. **BSW Tree-Like Resolution Size–Width Lower Bound (`XilonaiEtapa8.bsw_treelike_size_width_lower_bound`):**  
   For any CNF $F$ with initial clause widths $\le w_0$, if every Resolution refutation requires width $\ge W$, then every tree-like refutation $p$ satisfies $2^{W - w_0} \le 2 \cdot p.\text{leaves}$.  
   *Explicitly NOT proved:* general DAG Resolution size–width via random restrictions (BSW 2001, Thm 3.5), algebraic resolution over $\mathbb{Z}_m$ ($m > 2$), or Frege / Extended Frege lower bounds.
2. **Exact Rational $\mathbb{Q}$ Farkas Soundness & 1D Alternative (`XilonaiEtapa8.farkas_rational_certificate_soundness`, `XilonaiEtapa8.farkas_1d_complete_alternative_Q`):**  
   Upgrades Stage 7's integer certificate soundness (`XilonaiEtapa7.farkas_multi_row_unsat_universal`) to exact rationals `RatQ` and proves full soundness + completeness in 1D.  
   *Explicitly NOT proved:* $n$-variable ($n \ge 2$) completeness over $\mathbb{Q}$ in `Init`-only Lean 4.

## 2. Seven-Verifier Empirical Proof-System Separation Matrix
| Instance | Vars | Clauses | CaDiCaL DRAT | `drat-trim` / C++17 | Kissat | LRAT / `lrat-check` | Gauss $\mathbb{F}_2$ | Cutting Planes $\mathbb{Q}$ / Py `Fraction` | Z3 | cvc5 `--check-proofs` |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| Tseitin_Ladder_6v | 9 | 24 | UNSAT (30) | OK | UNSAT | OK (30) | UNSAT (5) | LP_FEASIBLE_NEED_CUTS | UNSAT | UNSAT (OK) |
| Tseitin_Circulant_8v | 12 | 32 | UNSAT (66) | OK | UNSAT | OK (66) | UNSAT (7) | LP_FEASIBLE_NEED_CUTS | UNSAT | UNSAT (OK) |
| Tseitin_TwistedChordal_10v | 15 | 40 | UNSAT (87) | OK | UNSAT | OK (87) | UNSAT (9) | LP_FEASIBLE_NEED_CUTS | UNSAT | UNSAT (OK) |
| PHP_3_4 | 12 | 22 | UNSAT (15) | OK | UNSAT | OK (15) | INCONCLUSIVE | UNSAT_LP_EXACT + PyQ | UNSAT | UNSAT (OK) |
| PHP_4_5 | 20 | 45 | UNSAT (59) | OK | UNSAT | OK (59) | INCONCLUSIVE | UNSAT_LP_EXACT + PyQ | UNSAT | UNSAT (OK) |
| CliqueColoring_K4_3col | 12 | 34 | UNSAT (16) | OK | UNSAT | OK (16) | INCONCLUSIVE | UNSAT_LP_EXACT | UNSAT | UNSAT (OK) |

## 3. Connection to $P$ versus $NP$ and the Three Complexity Barriers
- **Relativization (Baker–Gill–Solovay 1975):** Oracles separate and collapse $P$ vs $NP$; concrete proof-system lower bounds are non-relativizing syntactically, yet stop strictly below Extended Frege.
- **Natural Proofs (Razborov–Rudich 1997):** Resolution/BSW bounds evade naturalness only because Resolution is weak; extending them to Frege re-encounters the Natural Proofs barrier.
- **Algebrization (Aaronson–Wigderson 2009):** Low-degree algebraic techniques alone cannot separate $P$ from $NP$.
- **Unambiguous Scientific Statement:** Exponential lower bounds in Tree-Like Resolution, DAG Resolution, Polynomial Calculus, or Cutting Planes **do NOT resolve $P$ versus $NP$** (Cook–Reckhow 1979).
