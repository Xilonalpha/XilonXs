# A Constructive Lean 4 Compiler for Shared-Prefix Doubling Reuse (SPDR) and Universal $\forall k \ge 0$ Addition-Chain Lifting (with Primary Literature Audit)

**Project:** XILONAI — Stage 7 Original Mathematical Research  
**Classification:** `EXTENSIE_REZULTAT_CUNOSCUT` (`BINGO INTERMEDIAR` — NU revendică `BINGO MONDIAL` peste Hansen 1959 / Knuth 1969 / Clift 2011)  
**Date:** December 10, 2026

## Abstract
We replace finite-$k$ verification ($k = 0..8$) and out-of-bounds `getD` chain definitions with a fully constructive addition-chain compiler `compileSPDR` formalized in Lean 4.14.0 (`Init`-only, constructive axioms `[propext, Quot.sound]`). Under the strict in-bounds predicate `ValidAddList` (requiring $i < p \land j < p$ at every step), we prove `XilonaiEtapa7.spdr_compile_valid_and_exact` and the universal doubling extension theorem `XilonaiEtapa7.spdr_universal_doubling_extension` valid for **all** $k \in \mathbb{N}$ simultaneously. Instantiating on the smallest non-star number $n = 12509$ ($\ell(12509) = 17 < \ell^*(12509) = 18$) yields `XilonaiEtapa7.spdr_clift12509_all_k`: a constructive valid addition chain for $2^{12509 \cdot 2^k} - 1$ of length $\le 12509 \cdot 2^k + 17 + k$ for every $k \ge 0$. We explicitly align priority with primary literature: Knuth (1969), Hansen (1959), and Clift (2005/2011).

## 1. Central Lean 4 Theorems
- `XilonaiEtapa7.spdr_compile_valid_and_exact`: For any valid step sequence `stepsRev`, `compileSPDR stepsRev` satisfies `ValidAddList`, ends at `some (2^target - 1)`, and has exact length `1 + stepsRev.length + doublingBudgetRev ...`.
- `XilonaiEtapa7.spdr_universal_doubling_extension`: For any base chain with `doublingBudget ≤ target - 1` and **all** $k \in \mathbb{N}$, `compileSPDR (appendDoubleRev k stepsRev)` is strictly valid, reaches $2^{T \cdot 2^k} - 1$, and satisfies the exact Scholz–Brauer bound with $0$ excess.
- `XilonaiEtapa7.spdr_clift12509_all_k`: Universal instantiation for $12509 \cdot 2^k$ ($\forall k \in \mathbb{N}$).

## 2. Independent Exact & Modular Verification ($k = 0$ Exact BigInt, $k = 0..1000$ Mod $2^{61}-1$)
- **$k = 0$ ($n = 12509$):** Exact $O(L)$ BigInt verification of all 12525 additions (chain length 12526, Scholz bound 12525, excess 0): `allStepsStrictlyInBoundsValid = true`, `lastEqualsTwoPowNMinusOneExactBigInt = true`.
- **$k = 0..1000$:** 1001 exponents up to $12509 \cdot 2^{1000}$ verified modulo Mersenne prime 2^61 - 1 = 2305843009213693951: `allFormulaAndModularChecksPassed = true`.

| $k$ | Exponent Digits | Chain Length Formula | Scholz Bound | Excess | Mod $2^{61}-1$ Check |
| :---: | :---: | :--- | :--- | :---: | :---: |
| 0 | 5 | `12526` | `12526` | 0 | PASS |
| 1 | 5 | `25036` | `25036` | 0 | PASS |
| 2 | 5 | `50055` | `50055` | 0 | PASS |
| 5 | 6 | `400310` | `400310` | 0 | PASS |
| 8 | 7 | `3202329` | `3202329` | 0 | PASS |
| 10 | 8 | `12809243` | `12809243` | 0 | PASS |
| 50 | 20 | `14083881934694383683` | `14083881934694383683` | 0 | PASS |
| 100 | 35 | `158570413582...96048501` | `158570413582...96048501` | 0 | PASS |

## 3. Primary Literature Correction & Honest Attribution
1. **Knuth (1969)** (*The Art of Computer Programming*, Vol. 2): established that $n = 12509$ is the smallest integer with $\ell(n) = 17 < \ell^*(n) = 18$ (smallest non-star integer).
2. **Hansen (1959)**: generalized Brauer's theorem to *Hansen chains*, which already establish the Scholz–Brauer inequality for $n = 12509$ and the family $12509 \cdot 2^k$.
3. **Clift (2005/2011)**: proved that the smallest **non-Hansen** integer is $n = 5,784,689$ (not $12509$).

Therefore, while `spdr_universal_doubling_extension` provides a fully constructive, strict in-bounds Lean 4 compiler lifting valid SPDR chains for all $k \ge 0$, it is honestly classified as `EXTENSIE_REZULTAT_CUNOSCUT` rather than a world-first proof over Hansen (1959).
