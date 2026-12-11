# Strict In-Bounds Addition-Chain Lower and Upper Bounds in Lean 4, Canonical DAG Topology Reduction, and Nine-Small-Step Family Analysis (Kernel-Independent)

**Project:** XILONAI — Stage 8 Addition-Chain Formalization & Structural Analysis  
**Classification:** `FORMALIZARE_INDEPENDENTA` (`BINGO INTERMEDIAR` — 100% independent de Kernel și Clift; NU revendică `BINGO MONDIAL` peste Hansen 1959 / Knuth 1969 / Clift 2011)  
**Date:** December 10, 2026

## Abstract
We eliminate the last remaining out-of-bounds `getD` loophole from Stage 5's addition-chain formalization by proving three universal theorems under the strict in-bounds predicate `XilonaiEtapa8.ValidAddList` in pure-`Init` Lean 4.14.0: (1) the universal binary lower bound $xs[p] \le 2^p$, i.e., $\ell(n) \ge \lceil \log_2 n \rceil$ (`XilonaiEtapa8.validAddList_exponential_upper_bound`), (2) the strict in-bounds Hamming-weight bound $\text{hw}(xs[p]) \le 2^{\text{countNonDoublings}(xs, p)}$ (`XilonaiEtapa8.validAddList_hamming_le_two_pow_nondoublings_strict`), and (3) unbounded doubling-tower invariance (`XilonaiEtapa8.validAddList_append_doublings_universal`). We explicitly distinguish constructive upper bounds (such as `XilonaiEtapa7.spdr_clift12509_all_k`) from proven minimal chain lengths $\ell(\cdot)$, and pair the Lean proofs with an independent empirical analysis of small-step distributions ($n = 1..256$), canonical DAG topology reduction (256 unique canonical topologies across 263 chains), and 9-small-step witness families.

## 1. Central Lean 4 Theorems (Strict In-Bounds `ValidAddList`)
- `XilonaiEtapa8.validAddList_exponential_upper_bound`: $\forall p < |xs|,\; xs[p] \le 2^p$.
- `XilonaiEtapa8.validAddList_hamming_le_two_pow_nondoublings_strict`: $\forall p < |xs|,\; \text{hw}(xs[p]) \le 2^{\text{countNonDoublings}(xs, p)}$ (replaces Stage 5 `getD` version).
- `XilonaiEtapa8.validAddList_append_doublings_universal`: arbitrary strict chain lifting to $T \cdot 2^k$ for all $k \in \mathbb{N}$.
- **Upper-Bound Audit on `XilonaiEtapa7.spdr_clift12509_all_k`:** Establishes the constructive upper bound $\ell(2^{12509 \cdot 2^k} - 1) \le 12509 \cdot 2^k + 17 + k$, NOT proven minimal length $\ell(\cdot)$, and is already covered theoretically by **Hansen (1959)** chains (with Knuth 1969 identifying $n = 12509$ as smallest non-star and Clift 2005/2011 identifying $n = 5{,}784{,}689$ as smallest non-Hansen).

## 2. Exact Small-Step Distribution ($n = 1..256$) & Featured 9-Small-Step / High-Hamming Families
| Target Family | $n$ | $\ell_{\text{chain}}$ | $\lfloor \log_2 n \rfloor$ | Small Steps $s$ | $\text{hw}(n)$ | Non-Doublings | Star? | Binary Carries |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| Smallest s=3 target (n=23) | 23 | 6 | 4 | 2 | 4 | 3 | Yes | 5 |
| Classic s=4 benchmark (n=191) | 191 | 11 | 7 | 4 | 7 | 5 | Yes | 11 |
| Classic high-Hamming s=4 (n=379) | 379 | 12 | 8 | 4 | 7 | 5 | Yes | 12 |
| Knuth (1969) smallest non-star (n=12509) | 12509 | 17 | 13 | 4 | 8 | 4 | No | 19 |
| Mersenne-exponent family 2^15 - 1 = 32767 (factorization chain) | 32767 | 19 | 14 | 5 | 15 | 5 | Yes | 84 |
| High-Hamming Mersenne family (n = 4194303 = 2^22 - 1, hw = 22) | 4194303 | 27 | 21 | 6 | 22 | 6 | Yes | 165 |
| 9-small-step explicit binary-window witness (n = 349525 = (4^10-1)/3, s_bound ≤ 9) | 349525 | 27 | 18 | 9 | 10 | 9 | Yes | 90 |

## 3. Independence & Open Boundaries
All code, canonical DAG reducers, and Lean 4 proofs are 100% independent of Kernel and Clift's implementation. Both the general Scholz–Brauer conjecture for non-Hansen families ($n \ge 5{,}784{,}689$) and Stolarsky's conjecture ($\ell(n) \ge \lambda(n) + \log_2 \nu(n)$) remain explicitly open.
