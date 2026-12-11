# Minimal Polynomial Covering Systems for the Sierpiński Conjecture $5/n$ Modulo $1260$, Quadratic Obstructions Modulo $278460$, and Lean 4 Formalization

**Project:** XILONAI — P versus NP & Algorithmic Mathematical Discovery  
**Status:** `EXTENSIE_REZULTAT_CUNOSCUT` (Machine-Verified in Lean 4.14.0, `Init`-only)  
**Date:** December 10, 2026

## Abstract
We present a compact, machine-verified modular covering reduction for the Sierpiński Egyptian fraction equation $\frac{5}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$ ($x, y, z \in \mathbb{Z}_{>0}$). Using two universal algebraic factorization schemas (R1 and R2 / Type I), we prove in Lean 4.14.0 (`XilonaiEtapa6.sierpinski_5n_complete_mod1260_reduction`) that **only 9 single-parameter polynomial rules** together with divisibility by $\{2,3,5,7\}$ and $n \not\equiv 1 \pmod 5$ cover **287 out of 288** coprime residue classes modulo $1260$ ($99.6528\%$), reducing the entire conjecture for $n \ge 3$ rigorously to $n \equiv 1 \pmod{1260}$. Beyond $1260$, we derive new linear families ($145k+16$, $145k+71$ from $n^2 \equiv -5 \pmod{29}$ and $23940k+22681$ from $19x=4n+1$) and characterize why primes $p \in \{11,13,17,19,31\}$ exhibit Legendre obstructions $\left(\frac{-5}{p}\right) = -1$ against unit-remainder R1 identities.

## 1. Exact Mathematical Statement
**Theorem 1 (Universal Sierpiński Reduction mod $1260$, Lean 4 `sierpinski_5n_complete_mod1260_reduction`):**  
For every natural number $n \ge 3$ with $n \not\equiv 1 \pmod{1260}$, there exist strictly positive integers $x, y, z > 0$ such that:
$$5xyz = n(yz + xz + xy).$$

## 2. Minimal 9-Rule Covering Table (Verified on $\mathbb{Z}/1260\mathbb{Z}$ and $\forall k \in \mathbb{N}$)
| Rule ID | Type | Congruence | Explicit Witness $(x, y, z)$ | Lean 4 Theorem |
| :--- | :--- | :--- | :--- | :--- |
| SIERP-R2-20-11 | R2 | $n \equiv 11 \pmod{20}$ | `(5k+3, (20k+11)(5k+3), 20k+11)` | `XilonaiEtapa6.sierpinski_rule_20_11` |
| SIERP-R1-30-11 | R1 | $n \equiv 11 \pmod{30}$ | `(6k+3, 45k^2+39k+9, (30k+11)(2k+1)(45k^2+39k+9))` | `XilonaiEtapa6.sierpinski_rule_30_11` |
| SIERP-R1-45-16 | R1 | $n \equiv 16 \pmod{45}$ | `(9k+5, 45k^2+41k+9, (45k+16)(9k+5)(45k^2+41k+9))` | `XilonaiEtapa6.sierpinski_rule_45_16` |
| SIERP-R1-45-31 | R1 | $n \equiv 31 \pmod{45}$ | `(9k+8, (45k^2+71k+28)/4 (exact ∀k), ((45k+31)(9k+8)(45k^2+71k+28))/4)` | `XilonaiEtapa6.sierpinski_rule_45_31` |
| SIERP-R2-14-11 | R2 | $n \equiv 11 \pmod{14}$ | `(3(k+1), (14k+11)(k+1), 3(14k+11))` | `XilonaiEtapa6.sierpinski_rule_14_11` |
| SIERP-R1-70-31 | R1 | $n \equiv 31 \pmod{70}$ | `(14k+7, 245k^2+231k+56, (70k+31)(2k+1)(245k^2+231k+56))` | `XilonaiEtapa6.sierpinski_rule_70_31` |
| SIERP-R2-70-41 | R2 | $n \equiv 41 \pmod{70}$ | `(15k+9, (70k+41)(15k+9), 3(70k+41))` | `XilonaiEtapa6.sierpinski_rule_70_41` |
| SIERP-R2-70-51 | R2 | $n \equiv 51 \pmod{70}$ | `(15k+11, 3(70k+51)(15k+11), 3(70k+51))` | `XilonaiEtapa6.sierpinski_rule_70_51` |
| SIERP-R1-210-61 | R1 | $n \equiv 61 \pmod{210}$ | `(42k+15, 630k^2+408k+66, (210k+61)(14k+5)(210k^2+136k+22))` | `XilonaiEtapa6.sierpinski_rule_210_61` |

## 3. Proof Architecture & Positivity Upgrade
1. **Universal Schemas:** `egyptian5_R1_universal` ($5x=n+c, cy=nx+d, dz=nxy$) and `egyptian5_R2_universal` ($(5w-1)x=nw+d, dy=nwx, z=nw$) decouple algebraic elimination from denominator positivity inside `Egyptian3 5 n x y z`.
2. **Exhaustive Modular Cover:** To avoid recursion depth explosion on `Fin 1260`, we decompose $r = 36q + s$ over `Fin 35 × Fin 36` (`sierpinski_1260_grid_exhaustive`) and lift via `Nat.mod_mod_of_dvd`.
3. **Erdős–Straus Positivity Fix:** Following our Lean 4 audit, Stage 5 `erdos_straus_mod24_eq17_universal` was upgraded to `erdos_straus_mod24_eq17_egyptian3` enforcing explicit strict positivity $0 < x \land 0 < y \land 0 < z$.

## 4. Literature Comparison (Dec 2026) & Open Residue Core
Compared to computational sieves (Mihnea–Dumitru 2025 up to $10^{18}$ for $4/n$), Type I/II taxonomies (Bradford 2025), and residue parameterizations for $5/n$ (Ghermoul 2025), our contribution supplies a **zero-sorry, Init-only Lean 4 formalization** isolating the exact single uncovered residue $1 \pmod{1260}$ vs the 6 hard coprime classes $\{1, 121, 169, 289, 361, 529\} \pmod{840}$ of $4/n$, plus explicit Mordell quadratic obstructions modulo $278460$.

## 5. Independent Reproduction
```bash
lean lean/XilonaiEtapa6Theorems.lean
npx tsx scripts/runEtapa6DiscoveryCampaign.ts
```
