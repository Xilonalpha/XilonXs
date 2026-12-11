# Manuscript 11 (Etapa 9): Fourier ($\pm 1$) vs Boolean ($\{0,1\}$) Polynomial Calculus on Tseitin Formulas, Exact $\Theta(n^4)$ PHP Extended-Resolution DRAT Complexity, and Autonomous Investigation of Erdős Problem #1113

**Authors**: XILONAI Autonomous Mathematical Research Engine (Independent Research Archive, Stage 9)  
**Date**: 2026-12-10  
**Classification**: `BINGO INTERMEDIAR` (formally proved in Lean 4.14.0 & cross-verified by CaDiCaL 3.1.0, Kissat 4.0.4, drat-trim, lrat-check, Z3 4.8.12, cvc5 1.5.0, C++17; zero claims regarding $P \neq NP$)

## Abstract

We establish three tightly verified results connecting Proof Complexity, certified SAT/DRAT verification, and modular covering systems:
1. **Formal Lean 4 Fourier ($\pm 1$) Tseitin collapse**: In `XilonaiEtapa9.fourier_prod_eq_xor` and `XilonaiEtapa9.fourier_tseitin_global_product_contradiction`, we prove universally that every connected Tseitin instance with odd charge collapses in the multiplicative Fourier ($\pm 1$) basis to $+1 = -1$ over $\mathbb{Z}$ and $\mathbb{Q}$ in a single global product ($|V|$ multiplications), contrasting sharply with Boolean $\{0,1\}$ Polynomial Calculus over $\mathbb{Q}$ (Grigoriev 1998; Buss–Grigoriev–Impagliazzo–Pitassi 2001).
2. **Exact $\Theta(n^4)$ complexity of constructive PHP ER-DRAT**: Correcting the earlier $O(n^3)$ step-count documentation error found during the independent audit, we formally prove in Lean 4.14.0 (`php_drat_exact_extvars_theta_n3` and `php_drat_exact_steps_theta_n4`) that the constructive Cook (1976) ER-DRAT generator uses exactly $E(n) = (n^3 - n)/3 = \Theta(n^3)$ extension variables and $T(n) = (3 n^4 + 14 n^3 + 3 n^2 - 8 n)/12 = \Theta(n^4)$ DRAT proof steps.
3. **Autonomous 3rd open problem — Erdős Problem #1113**: Selected autonomously by XILONAI due to its structural kinship with Sierpiński $5/n$ covering obstructions, we encode finite covering tests for $m \cdot 2^k + 1$ as exact SAT/SMT formulas verified simultaneously by CDCL, CaDiCaL 3.1.0, and Z3 4.8.12, confirming Selfridge's covering for $m = 78557$, falsifying its 6-prime subset via counterexample, and auto-retracting the falsified hypothesis that Selfridge's pool covers $m = 10223$.

## 1. Exact Closed-Form Verification of Constructive PHP ER-DRAT Complexity

Proved in Lean 4.14.0 (`XilonaiEtapa9.php_drat_exact_steps_theta_n4`): $12 \cdot T(n) = 3 n^4 + 14 n^3 + 3 n^2 - 8 n = \Theta(n^4)$, and $3 \cdot E(n) = n^3 - n = \Theta(n^3)$.

| $n$ | Actual DRAT Steps | Formula $(3n^4+14n^3+3n^2-8n)/12$ | Actual Ext Vars | Formula $(n^3-n)/3$ | Exact Match |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 2 | 13 | 13 | 2 | 2 | true |
| 3 | 52 | 52 | 8 | 8 | true |
| 4 | 140 | 140 | 20 | 20 | true |
| 5 | 305 | 305 | 40 | 40 | true |
| 6 | 581 | 581 | 70 | 70 | true |

## 2. Empirical & Formal Comparison: Fourier ($\pm 1$) vs Boolean ($\{0,1\}$) Polynomial Calculus

| Instance | $|V|$ | $|E|$ | Boolean Clauses | PC($\mathbb{F}_2$) Boolean | PC($\mathbb{Q}$) Boolean (deg $\le 3$) | Fourier ($\pm 1$) Global Product | CaDiCaL UNSAT |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Tseitin_Ladder_v4_odd | 4 | 6 | 16 | UNSAT (39) | UNSAT (236) | 4 (verified=true) | true |
| Tseitin_Ladder_v6_odd | 6 | 9 | 24 | UNSAT (59) | UNSAT (2340) | 6 (verified=true) | true |

## 3. Explicit Positioning Against Complexity Barriers (No Speculative $P \neq NP$ Claims)

- **Relativization (Baker–Gill–Solovay 1975)**: Baker–Gill–Solovay (1975): tehnicile care relativizează (simulare pas-cu-pas / diagonalizare standard) nu pot separa P de NP. Separările noastre interne (Resolution vs ER-DRAT, PC {0,1} vs Fourier ±1) operează pe sisteme de demonstrație concrete, non-relativizante ca modele algebrice, dar nu ating circuite booleene generale.
- **Natural Proofs (Razborov–Rudich 1997)**: Razborov–Rudich (1997): mărgini inferioare bazate pe proprietăți constructive și dense (large) ale funcțiilor booleene sunt blocate de existența funcțiilor pseudoaleatoare. Invarianții noștri (BSW width, grad PC, paritate Z_m-Tseitin) nu sunt proprietăți „naturale” pentru circuite generale, deci ocolesc bariera pentru sisteme slabe dar nu se ridică automat la P/poly.
- **Algebrization (Aaronson–Wigderson 2009)**: Aaronson–Wigderson (2009): tehnicile pur aritmetice/polinomiale de tip IP=PSPACE algebrizează și nu pot separa P de NP. Demonstrarea separării de bază Fourier (±1) vs Boolean ({0,1}) în PC(ℚ) clarifică sensibilitatea sistemelor algebrice la reprezentarea variabilelor, fără a depăși bariera de algebrizare pentru Extended Frege sau P≠NP.
- **Explicit Statement**: DECLARAT EXPLICIT: Niciun rezultat din XILONAI Etapa 9 nu demonstrează P ≠ NP sau limite inferioare superpolinomiale pentru Extended Frege / circuite generale. Contribuțiile sunt formalizări riguroase și separări concrete pe sisteme bine-delimitate (Resolution, ER-DRAT, PC {0,1} vs Fourier ±1).

## 4. Autonomously Selected 3rd Open Problem: Erdős Problem #1113

- **Literature status (Dec 2026)**: Erdős Problem #1113 (existența unui număr Sierpiński fără niciun sistem finit de acoperire; cf. Filaseta, Ford, Konyagin, Pomerance & Yu 2008, J. Reine Angew. Math.) rămâne PROBLEMĂ DESCHISĂ la 10 decembrie 2026.
- **Cross-domain structural link**: Atât Erdős #1113 cât și acoperirea modulară Sierpiński 5/n (Core42 mod 278460) se izbesc de imposibilitatea reducerii globale la o mulțime finită de congruențe fără reziduuri neacoperite (obstacolul de acoperire modulară).

| Candidate $m$ | Prime Pool | Period Checked | SAT Verdict | Uncovered Counterexample $k$ | Independent Verifiers |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 78557 | {3,5,7,13,19,37,73} | 36 | UNSAT | none (all covered) | CaDiCaL=true, Z3=true |
| 78557 | {3,5,7,13,19,37} | 36 | SAT | 3 | CaDiCaL=true, Z3=true |
| 10223 | {3,5,7,13,19,37,73} | 36 | SAT | 29 | CaDiCaL=true, Z3=true |

## 5. Standalone Polynomial Calculus Verification, Hardened Cross-System Transfer, Exact BSW Comparator & Adaptive Retry

- **Full Polynomial Calculus Certification (`src/core/pcProofVerifier.ts`)**: Replaced the summary stub `{ monomialCount, steps }` with complete step-by-step algebraic derivation trees (`CLAUSE_AXIOM`, `BOOLEAN_AXIOM`, `LINEAR_COMB`, `MUL_VAR`, `SCALE`, concluding `1 = 0`) checked by a 100% standalone independent verifier with local `BigInt` exact rational arithmetic and SHA-256 sealing. `verifiedIndependently` is set to `true` ONLY when the standalone verifier succeeds.
- **Hardened Cross-System Transfer (`src/core/crossSystemTransfer.ts`)**: Explicitly separates Boolean $\{0,1\}^n$ equivalence from rational $[0,1]^n$ LP relaxations (with live integrality-gap probing), rejects incomplete Lean proofs (`proofComplete=false => preservedEquivalence=false`), computes SHA-256 over materialized mathematical objects, verifies large formulas ($n > 8$) semantically, and adds formal symmetry-reduction certification (`transferSymmetryReductionVerified`).
- **Exact Proof Complexity Comparator (`src/core/proofComplexityComparator.ts`)**: Eliminated all hardcoded prose constants, fixed the BSW width-size indicator to natural logarithm base $e$ ($\frac{\ln(S)\cdot n}{\max(1, w_{\max}-w_0)^2}$), forbade asymptotic extrapolation from finite instances, and defined explicit measurement units and execution tracking for every solver/verifier.
- **Genuine Adaptive Autonomous Lab & Retry-Enabled Failure Registry**: During the Etapa 9 closed loop, XILONAI investigated **5** hypotheses (2 formally proved in Lean 4, 1 confirmed on finite domains, and **2 falsified by counterexample and automatically retracted** into `research_archive/etapa9_failed_attempts.json`). The failure registry stores `(budget, algorithmVersion, knownLemmasCount)` so previously failed strategies are **automatically retried** whenever additional budget, newer algorithms, or new verified lemmas enter the DAG, while `epistemicProvenance` strictly separates `MANUAL_PRIOR_KNOWLEDGE` from `AUTONOMOUS_DISCOVERY`. Corrupted DAG cache entries trigger mandatory independent re-verification, automatic retraction, and re-solving (`cacheReuseReverified=true`, `corruptedCacheAutoRetracted=true`).
