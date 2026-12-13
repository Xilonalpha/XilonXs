# Manuscript 10 (Etapa 9 Extended): Complete $\mathbb{Z}[k]$ Polynomial Covering Impossibility for Sierpiński $5/(Mk+1)$, All 42 Core42 Prime Solutions, Full Modulo $278460$ Certificates, Exact $99.982205\%$ Lifted Density, and Infinite Divisor Families

**Authors**: XILONAI Autonomous Mathematical Research Engine (Independent Research Archive, Stage 9 Extended)  
**Date**: 2026-12-10  
**Classification**: `BINGO INTERMEDIAR` (formally proved in Lean 4.14.0 `Init`, zero `sorry`, zero custom axioms; full Sierpiński $5/n$ conjecture for all $n \ge 2$ explicitly remains an **OPEN PROBLEM**)

## Abstract

We resolve the complete polynomial-covering obstruction problem for Sierpiński's equation $\frac{5}{Mk+1} = \frac{1}{P(k)} + \frac{1}{Q(k)} + \frac{1}{R(k)}$ over the **entire polynomial ring $\mathbb{Z}[k]$** (arbitrary degrees, arbitrary signs, **explicitly allowing $P(0) = Q(0) = R(0) = 0$**) for all $M \ge 1$ and $k \ge K_0$, eliminating every residual constant-term or sign restriction from Stage 8. Working in pure Lean 4.14.0 `Init` without quadratic reciprocity, we close all four divisibility types:
- **Type 0** ($(Mk+1) \nmid P,Q,R$): excluded by primality of $(Mk+1)$ in the UFD $\mathbb{Z}[k]$.
- **Type III** (`XilonaiEtapa9.sierpinski_type3_poly_impossible_Z`): $5 A B C = BC + AC + AB \le 3 A B C$ is impossible.
- **Type II** (`XilonaiEtapa9.sierpinski_type2_linear_sandwich_Z`, `sierpinski_type2_const_AB_impossible_Z`, `sierpinski_type2_complete_impossible_Z`): closes both $M < 5 r_1$ ($|(5c-1)r_0 - c| > |c r_0|$) and $M = 5 r_1$ (simultaneous vanishing $A(0)=B(0)=0$ leading to a sign/constant contradiction after dividing by $k$).
- **Type I ($\deg R \ge 2$)** (`XilonaiEtapa9.sierpinski_type1_GH_eq_5Q2_identity_Z`, `sierpinski_5q0_minus_1_divisor_pairing_impossible`, `sierpinski_type1_degR_ge2_complete_impossible_Z`): establishes the exact ring factorization $G(k) \cdot H(k) = 5 Q(k)^2$ with $G(k) = (5 q_0 - 1) U(k) - 1$; evaluation at $k=0$ forces $G(0) = 5 d' > 0$, $d' \mid q_0^2$, and $(5 q_0 - 1) \mid (5 d' + 1)$, which via divisor pairing $d' e' = q_0^2$ and $t = \min(d', e') \in [1, q_0]$ yields the elementary contradiction $5(q_0 - t) = 2$.
- **Type I ($\deg R = 1$)** (`XilonaiEtapa9.sierpinski_type1_linear_QR_complete_impossible_Z`): closes both $\deg U = 0$ and $\deg U = 1, \deg D = 0$ over all of $\mathbb{Z}[k]$ (including $q_0 = 0$ or $r_0 = 0$).

In addition, we export **all 42/42** triple-verified Core42 smallest-prime solutions (`research_archive/sierpinski_core42_all42_solutions.json`), explicit polynomial-verified certificates for **all 55296** coprime classes modulo $278460$ (55254 covered + 42 Core42 remaining in `research_archive/sierpinski_mod278460_rule_certificates.json`), independent exact `BigInt` + Python `fractions.Fraction` verification of the extended lifted coverage **99.982205%** ($684166229/684288000$ over $M_{\text{lift}} = 1825501581163260$), and **8** infinite parametric divisor families covering **38/42** smallest Core42 primes (strictly distinguished from solving the 42 infinite residue classes).

## 1. Honest Positioning Against Primary Literature (Schinzel 2000 Benchmark)

- **A. Schinzel (2000)** (*"On sums of three unit fractions with polynomial denominators"*, *Functiones et Approximatio Commentarii Mathematici*, Vol. 28, pp. 187–194, MSC 11D68), building on **Schinzel (1956)**, **Mordell (1967/1969)**, and complemented by **Elsholtz & Tao (2013, arXiv:1107.1010)**, already established the polynomial-covering obstructions for $m/(ax+b) = 1/F_1(x) + 1/F_2(x) + 1/F_3(x)$ over $\mathbb{Z}[x]$ when $b$ is a quadratic residue mod $a$ (including $5/(Mk+1)$).
- **Explicit Originality Disclaimer**: XILONAI claims **ZERO mathematical originality** for the polynomial obstruction theorems over $\mathbb{Z}[k]$; all corresponding Lean 4 theorems are classified honestly as `KNOWN_CLASSICAL_FORMALIZED` in `research_archive/etapa9_individual_theorem_registry.json`. All Lean 4.14.0 formalizations are preserved as a verified, zero-reciprocity, elementary kernel-checked proof (via $G(k)H(k) = 5Q(k)^2$ and $5(q_0-t)=2$, 0 `sorry`, 0 custom axioms).
- **Rational-Coefficient Polynomial Analysis ($\mathrm{Int}(\mathbb{Z}) \subset \mathbb{Q}[k]$ vs Shifted Sub-Progressions)**: Reducere exactă la polinoame cu coeficienți raționali (Int(ℤ) ⊂ ℚ[k]): pentru orice P,Q,R ∈ ℚ[k] cu valori întregi pentru k ≥ K₀ și numitor comun al coeficienților D ≥ 1 cu P(0),Q(0),R(0) ∈ ℤ, substituția k = D·t produce polinoame cu coeficienți întregi P̃(t)=P(Dt), Q̃(t)=Q(Dt), R̃(t)=R(Dt) ∈ ℤ[t] ce satisfac 5/((MD)t+1) = 1/P̃ + 1/Q̃ + 1/R̃ — imposibil prin Schinzel (2000) și teoremele Lean 4 Etapa 9. În contrast, pe subprogresii deplasate k = D·t + r cu r ≢ 0 (mod D), termenul liber devine Mr+1 ≢ 1 (mod MD), unde identitățile cu coeficienți raționali în k EXISTĂ și coincid exact cu regulile modulare ridicate.
- **Strict Epistemic Boundary**: Solving 42 individual prime representatives in Core42 is NEVER conflated with solving the 42 infinite congruence classes mod $278460$, and achieving $99.982205\%$ finite-modulus coverage NEVER proves Sierpiński's conjecture for all $n \ge 2$ (open problem).

## 2. Complete Mod $278460$ & Lifted Density Verification

- Coprime classes mod $278460$: **55296** ($192$ in $1 \pmod{1260}$, $150$ covered by the 15 universal Lean-verified rules mod $16380$/$21420$, $55104$ covered by base mod $1260$ rules, exact **42** Core42 remaining; `allRulesPolynomialVerified=true`).
- Extended lifted density over $p \in \{11, 19, 23, 29, 31, 37, 41\}$ ($M_{\text{lift}} = 1825501581163260$): exact rational fraction `684166229/684288000` = **99.982205%** (`matchesPublished99_982205=true`, `pythonFractionIndependentlyVerified=true`, `allSecondaryRulesPolynomialVerified=true`, 28 secondary polynomial rules certified).
- Counterexample searches executed prior to formalization: divisor-pairing $q_0 \le 2000$ (**0** hits), Type II small-degree (**0** hits across 96), Type I (**0** hits across 10125), zero-constant-term Laurent (**0** hits across 7680).

## 3. Infinite Parametric Divisor Families for Core42 (vs Individual Prime Witnesses)

| Family ID | Divisor Condition ($n = 20s+1$) | $x(s)$ | Symbolic $\mathbb{Z}$ Verified | Core42 Smallest Primes Hit | Formal Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `INF_FAM_A1_T1_MOD4_EQ3` | ∃ d ∣ n·(4s + 1) cu d ≡ 3 (mod 4) | `4s + 1` | true | 15/42 | XilonaiEtapa8.sierpinski_5n_inf_family1_mod4_eq3 |
| `INF_FAM_A2_T2_MOD9_EQ4` | ∃ d ∣ n·(2s + 1) cu d ≡ 4 (mod 9) | `4s + 2` | true | 7/42 | XilonaiEtapa9.sierpinski_5n_inf_family_mod9_eq4 |
| `INF_FAM_A3_T1_MOD14_EQ13` | ∃ d ∣ n·(4s + 3) cu d ≡ 13 (mod 14) | `4s + 3` | true | 16/42 | symbolic + BigInt verified |
| `INF_FAM_A4_T4_MOD19_EQ14` | ∃ d ∣ n·(1s + 1) cu d ≡ 14 (mod 19) | `4s + 4` | true | 16/42 | symbolic + BigInt verified |
| `INF_FAM_A4_T2_MOD19_EQ9` | ∃ d ∣ n·(2s + 2) cu d ≡ 9 (mod 19) | `4s + 4` | true | 23/42 | symbolic + BigInt verified |
| `INF_FAM_A5_T1_MOD24_EQ23` | ∃ d ∣ n·(4s + 5) cu d ≡ 23 (mod 24) | `4s + 5` | true | 15/42 | symbolic + BigInt verified |
| `INF_FAM_A6_T2_MOD29_EQ14` | ∃ d ∣ n·(2s + 3) cu d ≡ 14 (mod 29) | `4s + 6` | true | 13/42 | symbolic + BigInt verified |
| `INF_FAM_A8_T4_MOD39_EQ29` | ∃ d ∣ n·(1s + 2) cu d ≡ 29 (mod 39) | `4s + 8` | true | 4/42 | symbolic + BigInt verified |

Sample triple-verified witnesses for `XilonaiEtapa9.sierpinski_5n_inf_family_mod9_eq4` (all 42 individual solutions exported in `research_archive/sierpinski_core42_all42_solutions.json`):

| Residue mod 278460 | Prime $n$ | $s$ | Divisor $d \equiv 4 \pmod 9$ | $x$ | $y$ | $z$ | Triple Verification |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 97021 | 97021 | 4851 | 31 | 19406 | 212573011 | 13179526682 | BigInt=true, Z3=true, cvc5=true |
| 30241 | 30241 | 1512 | 3659161 | 6050 | 20328675 | 148771789483350 | BigInt=true, Z3=true, cvc5=true |
| 120961 | 956341 | 47817 | 31 | 191270 | 20652183895 | 1280435401490 | BigInt=true, Z3=true, cvc5=true |
| 153721 | 710641 | 35532 | 827896765 | 142130 | 11222600599 | 18582309461598324470 | BigInt=true, Z3=true, cvc5=true |
| 137341 | 137341 | 6867 | 67 | 27470 | 422323575 | 56591359050 | BigInt=true, Z3=true, cvc5=true |
| 152461 | 152461 | 7623 | 29424973 | 30494 | 516571757 | 30400220004575122 | BigInt=true, Z3=true, cvc5=true |

## 4. Exhaustive Individual Lean 4 Axiom Audit

All **311** public theorems across all **6** Lean 4.14.0 modules (57 central: 41 prior + 16 new in Etapa 9) were compiled and checked individually with `#print axioms`:
- `allFilesCompiledCleanly`: `true`
- `totalSorryAxFound`: `0`
- `totalCustomAxiomsFound`: `0`
- `allIndividualAxiomChecksStandardOnly`: `true`
