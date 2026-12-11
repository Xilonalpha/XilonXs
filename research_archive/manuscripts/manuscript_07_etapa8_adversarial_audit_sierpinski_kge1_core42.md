# Adversarial Semantic Audit of 211 Lean 4 Theorems, Genuine $k \ge 1$ ($n \ge 2$) Polynomial Impossibility for Sierpiński's $5/n$ Conjecture, and Triple-Verified $42$-Core Prime Witnesses

**Project:** XILONAI — Stage 8 Adversarial Audit & Original Research  
**Classification:** `EXTENSIE_ORIGINALA_POSIBILA` / `PROBLEMA_DESCHISA` (`BINGO INTERMEDIAR` — NU revendică `BINGO MONDIAL`)  
**Date:** December 10, 2026

## Abstract
Following an external adversarial audit that correctly identified a domain-scope flaw in `XilonaiEtapa7.sierpinski_mod1_no_r1_r2_covering` (whose proof instantiated $k = 0$, i.e., $n = 1$, outside Sierpiński's domain $n \ge 2$), we execute an exhaustive semantic audit of all **211** prior Lean 4 theorems (extended to **288** theorems across 5 pure-`Init` Lean 4.14.0 modules, with 0 `sorry`, 0 custom axioms, and 0 circular dependency cycles). On the Sierpiński $5/n$ conjecture, we strictly separate the trivial $k \ge 0$ obstruction from the authentic domain $k \ge 1$ ($n \ge 2$): using a pure-`Init` Horner Polynomial Identity Theorem (`XilonaiEtapa8.intPoly_eq_all_of_all_ge`), we prove genuine $\forall k \ge K_0$ ($K_0 = 1$, never evaluating at $k = 0$) impossibility for **all non-negative-coefficient polynomials** $\mathbb{N}[k]$ of arbitrary degree (`XilonaiEtapa8.sierpinski_mod1_no_nonneg_poly_covering_ge`) and for **all integer polynomials** $\mathbb{Z}[k]$ with nonzero constant terms (`XilonaiEtapa8.sierpinski_mod1_no_int_poly_nonzero_const_covering_ge`). Conversely, we construct an explicit pole-cancelling $\mathbb{Z}[k]$ counterexample showing why arbitrary functions and pole-cancelling $\mathbb{Z}[k]$ coverings ($P(0) = Q(0) = 0$) on $k \ge 1$ remain a genuine **OPEN PROBLEM**. Finally, we formalize three universal infinite-prime constructive families on the $42$-element core $\text{Core}_{13} \times \text{Core}_{17} \pmod{278460}$, compute exact secondary-prime lifting densities across $p \in \{11,19,23,29,31,37,41\}$, and triple-verify constructive witnesses for the smallest prime representative of **all 42** core classes via exact BigInt, Z3 4.8.12, and cvc5 1.5.0.

## 1. Exhaustive Adversarial Audit Summary (288 Lean 4 Theorems)
- **Prior theorems audited individually:** 211 (across 4 files) + **77** new Stage 8 theorems = **288** total.
- **Zero `sorry`, zero custom axioms, zero circular dependencies** (`circularDependencyCyclesCount = 0`).
- **Critical & Moderate flags formally remediated in Stage 8:**
  1. `XilonaiEtapa7.sierpinski_mod1_no_r1_r2_covering` (CRITICAL — $k=0$ domain leak) → retracted for $k \ge 1$, replaced by `XilonaiEtapa8.sierpinski_mod1_no_nonneg_poly_covering_ge` & `sierpinski_mod1_no_int_poly_nonzero_const_covering_ge`, general $k \ge 1$ marked **OPEN PROBLEM**.
  2. `XilonaiEtapa7.farkas_multi_row_unsat_universal` (MODERATE — $\mathbb{Z}$ soundness only) → extended to $\mathbb{Q}$ soundness (`farkas_rational_certificate_soundness`) + full constructive 1D $\mathbb{Q}$ Alternative (`farkas_1d_complete_alternative_Q`).
  3. `XilonaiEtapa7.bsw_cyclic_tseitin_width_lower_bound` (MODERATE — width-only semantic 2-premise model) → extended with Tree-Like Resolution exponential size–width lower bound (`bsw_treelike_size_width_lower_bound`).
  4. `XilonaiResearch.validChain_hamming_le_two_pow_nondoublings` (MINOR — `getD` loophole) → replaced by strict in-bounds `validAddList_hamming_le_two_pow_nondoublings_strict`.

## 2. Genuine $k \ge K_0$ ($n \ge 2$) Polynomial Impossibility & Open Problem Boundary
- **Proved in Lean 4 (`XilonaiEtapa8.sierpinski_mod1_no_nonneg_poly_covering_ge`):** For ANY modulus $M$, ANY starting threshold $K_0$ (including $K_0 = 1$, strictly $n \ge 2$), and ANY $P, Q, R \in \mathbb{N}[k]$ of arbitrary degree, $\neg(\forall k \ge K_0,\; \text{Egyptian3 } 5 (Mk+1) (P(k)) (Q(k)) (R(k)))$.
- **Proved in Lean 4 (`XilonaiEtapa8.sierpinski_mod1_no_int_poly_nonzero_const_covering_ge`):** Same impossibility over $\mathbb{Z}[k]$ whenever $P(0), Q(0), R(0) \neq 0$.
- **Why general $\mathbb{Z}[k]$ with $P(0) = Q(0) = 0$ is genuinely an OPEN PROBLEM:** Taking $P(k) = k(10k^2 - 5k - 1)$ and $Q(k) = k(10k^2 + 1)$ gives $P(k), Q(k) > 0$ for all $k \ge 1$, yet $\lim_{k \to 0} (1/P(k) + 1/Q(k)) = (-5)/(-1) = +5$, bypassing the $n = 1$ bound $1/a + 1/b + 1/c \le 3$.

## 3. Three Universal Infinite-Prime Families & Secondary-Prime Lifting on Core42
- `XilonaiEtapa8.sierpinski_5n_inf_family1_mod4_eq3`: $n \equiv 1 \pmod{20},\; d \equiv 3 \pmod 4,\; d \mid (n+4)/5$.
- `XilonaiEtapa8.sierpinski_5n_inf_family2_mod5_eq3`: $n \equiv 1 \pmod 5,\; d \equiv 3 \pmod 5,\; d \mid (n+d+1)/5$.
- `XilonaiEtapa8.sierpinski_5n_inf_family3_mod5_eq4`: $n \equiv 1 \pmod{10},\; d \equiv 4 \pmod 5,\; 2d \mid (n+2d+1)/5$.
- **Secondary-prime lifting** across $p \in \{11, 19, 23, 29, 31, 37, 41\}$ (modulus `1825501581163260`) reduces uncovered coprime density inside $1 \pmod{1260}$ from **21.875%** (7/32 (= 42/192)) to **5.125%** (121771/2376000), reaching **99.982205%** total coprime coverage. **Caveat:** Finite-modulus coprime coverage NEVER proves Sierpiński's conjecture for all $n \ge 2$.

## 4. Triple-Verified Smallest Prime Representatives for ALL 42 Core Classes (BigInt + Z3 + cvc5)
All **42/42** smallest primes in $\text{Core}_{13} \times \text{Core}_{17} \pmod{278460}$ have explicit positive witnesses verified by BigInt (42/42), Z3 4.8.12 (42/42), and cvc5 1.5.0 (42/42). Sample rows:

| # | Mod 13 | Mod 17 | Smallest Prime $n$ | Witness $(x, y, z)$ | BigInt | Z3 | cvc5 |
| :-: | :-: | :-: | :-: | :--- | :-: | :-: | :-: |
| 1 | 1 | 1 | 1670761 | `(334153, 139572450113, 4101151332606927278891)` | OK | OK | OK |
| 2 | 1 | 2 | 589681 | `(117940, 3660367218, 127283737617125698260)` | OK | OK | OK |
| 3 | 1 | 5 | 131041 | `(26210, 381620515, 52428317907170966)` | OK | OK | OK |
| 4 | 1 | 6 | 999181 | `(199837, 49918333377, 906123638909104293579)` | OK | OK | OK |
| 5 | 1 | 7 | 196561 | `(39314, 858622182, 13708859601712467)` | OK | OK | OK |
| 6 | 1 | 9 | 540541 | `(108110, 6493098615, 15177718658188271946)` | OK | OK | OK |
| 7 | 1 | 15 | 180181 | `(36039, 463824513, 24486702821017929)` | OK | OK | OK |
| 8 | 2 | 1 | 1178101 | `(235624, 14609940528, 506944610285670241584)` | OK | OK | OK |
| 9 | 2 | 2 | 97021 | `(19406, 209198850, 3176430674445525)` | OK | OK | OK |
| 10 | 2 | 5 | 473761 | `(94753, 11222569013, 26514958989103282391)` | OK | OK | OK |
