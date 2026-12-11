# Complete Modular Covering Analysis of Sierpiński's $5/n$ Conjecture Modulo $278460$, Exact $42$-Class Obstruction Core, and Stage 8 Domain Correction ($k \ge 0$ vs $k \ge 1$)

**Project:** XILONAI — Stage 7 (Audited & Corrected in Stage 8)  
**Classification:** `EXTENSIE_REZULTAT_CUNOSCUT` (`BINGO INTERMEDIAR` — NU revendică `BINGO MONDIAL` peste Stewart 1964)  
**Date:** December 10, 2026

## Abstract
We extend the Lean 4.14.0 formalization of Sierpiński's Egyptian fraction conjecture $\frac{5}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$ ($n \ge 2$) from the single remaining class $n \equiv 1 \pmod{1260}$ to the full modulus $278460 = 1260 \times 13 \times 17$. Using two unified algebraic engines (`XilonaiEtapa7.egyptian3_of_r1_affine` and `XilonaiEtapa7.egyptian3_of_r2_affine`) instantiated on **15 universal affine rules** ($6$ modulo $16380$ and $9$ modulo $21420$), we prove in Lean 4 (`XilonaiEtapa7.sierpinski_5n_mod1260_eq1_mod278460_reduction`) that **150/192** (78.125%) coprime classes in $n \equiv 1 \pmod{1260}$ are solved constructively with strict positivity $0 < x, y, z$, bringing total coprime coverage modulo $278460$ to **55254/55296** (99.924%). The exact remaining obstruction core is the **42-element** Cartesian product $\text{Core}_{13} \times \text{Core}_{17} = \{1, 2, 3, 7, 9, 10\} \times \{1, 2, 5, 6, 7, 9, 15\}$.

**Stage 8 Adversarial Audit Correction ($k \ge 0$ vs $k \ge 1$):** An external audit correctly flagged that `XilonaiEtapa7.sierpinski_mod1_no_r1_r2_covering` establishes impossibility only over $\forall k \ge 0$ by instantiating $k = 0$ ($n = 1$, outside Sierpiński's domain $n \ge 2$). We strictly separate that $k \ge 0$ observation from the relevant domain $k \ge 1$ ($n \ge 2$). In `manuscript_07_etapa8_adversarial_audit_sierpinski_kge1_core42.md` and `lean/XilonaiEtapa8Theorems.lean`, we prove genuine $\forall k \ge K_0$ ($K_0 = 1$, never evaluating at $k = 0$) impossibility for all non-negative-coefficient polynomials $\mathbb{N}[k]$ and all $\mathbb{Z}[k]$ polynomials with nonzero constant terms, while explicitly marking arbitrary functions and pole-cancelling $\mathbb{Z}[k]$ coverings on $k \ge 1$ as an **OPEN PROBLEM**.

## 1. Central Lean 4 Theorems (Zero `sorry`, Standard Axioms Only)
- `XilonaiEtapa7.sierpinski_5n_mod1260_eq1_mod278460_reduction` (150/192 coprime classes in $1 \pmod{1260}$, strict positivity $0 < x, y, z$)
- `XilonaiEtapa7.sierpinski_n_eq1_impossible` (auxiliary lemma strictly for $n = 1$)
- `XilonaiEtapa7.sierpinski_mod1_no_r1_r2_covering` (strictly scoped to $\forall k \ge 0$, NOT general $k \ge 1$; superseded on $k \ge 1$ by Stage 8 polynomial identity theorems)
- `XilonaiEtapa7.sierpinski_linear_pair_remainder_nonpos` (degree-cancelling linear pair obstruction)
- `XilonaiEtapa7.erdos_straus_mod4_eq2_egyptian3` & `XilonaiEtapa7.erdos_straus_mod8_eq5_egyptian3` (complete positivity fix for Stage 5)

## 2. The 15 Universal Affine Rules Modulo $16380$ and $21420$
| Rule ID | Modulus | Residue | Type | Lean 4 Theorem | BigInt Checks ($k=0..29$) | Sample $k=0$ Witness $(x, y, z)$ |
| :--- | :---: | :---: | :---: | :--- | :---: | :--- |
| S278460-16380-2521 | 16380 | 2521 | R1 | `XilonaiEtapa7.sierpinski_mod16380_2521` | 30/30 | `(507, 91299, 2992142127)` |
| S278460-16380-3781 | 16380 | 3781 | R2 | `XilonaiEtapa7.sierpinski_mod16380_3781` | 30/30 | `(776, 30248, 1467028)` |
| S278460-16380-7561 | 16380 | 7561 | R2 | `XilonaiEtapa7.sierpinski_mod16380_7561` | 30/30 | `(1551, 60488, 93816888)` |
| S278460-16380-10081 | 16380 | 10081 | R2 | `XilonaiEtapa7.sierpinski_mod16380_10081` | 30/30 | `(2068, 80648, 41695016)` |
| S278460-16380-11341 | 16380 | 11341 | R2 | `XilonaiEtapa7.sierpinski_mod16380_11341` | 30/30 | `(2328, 90728, 3300231)` |
| S278460-16380-12601 | 16380 | 12601 | R1 | `XilonaiEtapa7.sierpinski_mod16380_12601` | 30/30 | `(2522, 3531086, 2158017912271)` |
| S278460-21420-1261 | 21420 | 1261 | R1 | `XilonaiEtapa7.sierpinski_mod21420_1261` | 30/30 | `(255, 23154, 2862470)` |
| S278460-21420-6301 | 21420 | 6301 | R2 | `XilonaiEtapa7.sierpinski_mod21420_6301` | 30/30 | `(1272, 151224, 1335812)` |
| S278460-21420-7561 | 21420 | 7561 | R1 | `XilonaiEtapa7.sierpinski_mod21420_7561` | 30/30 | `(1519, 337799, 554239317863)` |
| S278460-21420-12601 | 21420 | 12601 | R1 | `XilonaiEtapa7.sierpinski_mod21420_12601` | 30/30 | `(2527, 936551, 4260333973511)` |
| S278460-21420-15121 | 21420 | 15121 | R1 | `XilonaiEtapa7.sierpinski_mod21420_15121` | 30/30 | `(3026, 5084020, 6841916511380)` |
| S278460-21420-16381 | 21420 | 16381 | R2 | `XilonaiEtapa7.sierpinski_mod21420_16381` | 30/30 | `(3374, 114667, 7895642)` |
| S278460-21420-17641 | 21420 | 17641 | R2 | `XilonaiEtapa7.sierpinski_mod21420_17641` | 30/30 | `(3632, 123487, 448504784)` |
| S278460-21420-18901 | 21420 | 18901 | R2 | `XilonaiEtapa7.sierpinski_mod21420_18901` | 30/30 | `(3812, 453624, 432303672)` |
| S278460-21420-20161 | 21420 | 20161 | R2 | `XilonaiEtapa7.sierpinski_mod21420_20161` | 30/30 | `(4151, 141127, 83688311)` |

## 3. Exact 42-Class Remaining Core & Secondary Prime Sieve
The remaining 42 coprime residue classes modulo $278460$ satisfy:
$$n \equiv 1 \pmod{1260}, \quad n \bmod 13 \in \{1, 2, 3, 7, 9, 10\}, \quad n \bmod 17 \in \{1, 2, 5, 6, 7, 9, 15\}.$$
Exhaustive search over R2 parameterizations ($w \le 40$) on these residues yields 0 additional rules. Lifting modulo primes $p \in \{11, 19, 23, 29, 31, 37, 41\}$ further reduces the uncovered coprime density, but finite-modulus coprime coverage NEVER proves Sierpiński's conjecture for all $n \ge 2$, and the general $k \ge 1$ covering problem remains explicitly open.

## 4. Primary Literature Alignment
B. M. Stewart (1964) already established modular reductions up to $105{,}743{,}881$ excluding $n \equiv 1 \pmod{278460}$; modern computational sieves and classifications include Elsholtz & Tao (2013), Mihnea–Dumitru (2025), Bradford (2025), and Ghermoul (2025). Accordingly, this work is classified honestly as `EXTENSIE_REZULTAT_CUNOSCUT`: a complete, axiom-clean Lean 4 formalization of the mod-$278460$ reduction and exact $42$-class characterization, with the $k \ge 0$ vs $k \ge 1$ boundary rigorously corrected in Stage 8.
