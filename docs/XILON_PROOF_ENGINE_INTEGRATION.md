# XILONAI ↔ XILON PROOF ENGINE — Technical Integration Guide (`v3`)

This document specifies the modular, UI-independent interface between **XILONAI** (`src/core/*`, `lean/*`) and **XILON PROOF ENGINE** (Knuth–Stolarsky addition-chain & formal proof research), without modifying any external Kernel repository.

## 1. Architecture Separation & Trusted Core

All mathematical reasoning, certificate generation, independent verification, and discovery engines live exclusively in `/src/core/`, `/src/engine/`, `/lean/`, and `/scripts/`:

- `lean/XilonaiEngineRules.lean` — Universal (`∀`) Lean 4.14.0 (`Init`, zero `sorry`/`axiom`) formalizations of the engine's mathematical inference rules: Kummer binary carry conservation (`kummer_binary_carry_conservation`), Brauer block lifting (`brauer_block_lifting_rule`), doubling carry equality (`carryCount_self`), disjoint-bit additivity (`hamming_add_of_zero_carries`), SAT resolution & unit propagation soundness (`resolution_rule_sound`, `unit_propagation_sound`), and Farkas non-negative aggregation soundness (`farkas_dual_contradiction`).
- `src/core/symbolicParametricProver.ts` — Unbounded symbolic parametric proof engine for addition chains ($2^k - 1$, sparse sums $2^a+2^b+2^c$) with no finite ceiling on exponents, common-factor cancellation for binomial products using $\binom{n}{k}=\binom{n}{n-k}$ symmetry + $p$-adic Kummer carry balances, and automatic carry/chain invariant discovery.
- `src/core/crossSystemTransfer.ts` — Verified cross-system transfer engine (`CNF → SMT2/Z3`, `CNF → Linear ℚ Polytope`, `CNF → PC(F₂)/PC(ℚ)`, `DRAT → LRAT`, `CNF → Lean 4`) emitting audited `TransferCertificate` artifacts.
- `src/core/trustedKernelChecker.ts` — Minimal Trusted Computing Base (`XILONAI-MINIMAL-TCB/1.0`) independently auditing `BigInt` addition chains, parametric symbolic proofs, and incremental proof trees (acyclicity, complementary `±lit` branch coverage, leaf tails, and global RUP derivation).
- `src/core/adaptiveOrchestrator.ts` — Automatic paradigm selector across Lean 4, $\mathbb{F}_2$ Gaussian elimination, Cutting Planes $\mathbb{Q}$, ER-DRAT/LRAT, Polynomial Calculus, Z3, Kissat, CaDiCaL, internal CDCL, and unbounded symbolic proving, plus identical-instance head-to-head benchmarking.
- `src/core/xilonRegistry.ts` — Canonical SHA-256 registry (`XilonCanonicalRegistry`) eliminating double-counting and supporting full JSON bundle export/import (`research_archive/xilon_canonical_bundle.json`), including `parametricProofs`, `transferCertificates`, `graphArtifacts`, `symbolicArtifacts`, `lemmas`, `conjectures`, `certificates`, and `proofTrees`.
- `src/core/externalVerifiers.ts` — Real subprocess adapters with mathematical verification (`CaDiCaL 3.1.0`, `Kissat 4.0.4`, `drat-trim`, `lrat-check`, `Z3 4.8.12`, `Lean 4.14.0`, C++17 native verifier, Python 3.11 verifier).

## 2. Canonical Identifiers & Double-Counting Elimination

Every entity exported to `XILON PROOF ENGINE` carries a deterministic `sha256` computed over sorted-key canonical JSON:
- **Graphs**: Edge pairs normalized `u <= v` and lexicographically sorted (`graph_<hash16>`).
- **Symbolic Expressions**: Typed AST (`CONST | VAR | ADD | MUL | SUB | POW | BINOMIAL | HAMMING_WEIGHT | CHAIN_LEN`) hashed canonically (`sym_<hash16>`).
- **Lemmas & Conjectures**: Keyed by `(domain, formalStatement)` / `(family, statement, status)` so repeated runs increment `deduplicatedCount` instead of duplicating results.
- **Parametric Proofs & Transfer Certificates**: Keyed by deterministic ID / SHA-256 hash so Bridge round-trips remain idempotent.

## 3. REST Bridge & Endpoints

| Endpoint | Method | Purpose |
| :--- | :--- | :--- |
| `/api/xilon/bridge` | `POST` | Accepts `CNF_DIMACS`, `LINEAR_Q`, `ADDITION_CHAIN`, or `PARAMETRIC_ADDITION_CHAIN` problem specs and returns a `xilonai-xilon-bridge/v2` payload with verified certificates, lemmas, graphs, symbolic ASTs, parametric proofs, and transfer certificates (with optional canonical bundle registration). |
| `/api/research/lean-rules` | `GET` | Compiles `lean/XilonaiEngineRules.lean` live with `Lean 4.14.0` and returns verified universal theorem names. |
| `/api/research/symbolic-parametric` | `POST` | Generates unbounded parametric proofs, executes TCB checks, simplifies binomial ratios via common factors, and discovers carry invariants. |
| `/api/research/adaptive-solve` | `POST` | Automatically selects the optimal paradigm for CNF or parametric chain inputs and verifies cross-system transfers. |
| `/api/research/cross-transfer` | `POST` | Executes and audits transfers (`SMT2`, `LINEAR_Q`, `PC_F2`, `PC_Q`, `DRAT_TO_LRAT`, `LEAN4`). |
| `/api/research/tcb-verify` | `POST` | Runs `XILONAI-MINIMAL-TCB/1.0` directly on chains, parametric proofs, or incremental proof trees. |
| `/api/research/benchmark-international` | `POST` | Runs identical-instance comparisons across XILONAI Hybrid, XILONAI CDCL, `CaDiCaL 3.1.0`, `Kissat 4.0.4`, and `Z3 4.8.12`. |
| `/api/research/bundle` | `GET/POST` | Exports or imports a complete `xilon-unification/v2` canonical bundle cleanly. |
| `/api/research/export-release` | `GET` | Returns metadata and SHA-256 checksum for the reproducible release tarball (`exports/xilonai_complete_reproducible_archive.tar.gz`). |

## 4. Reproducible Release Archive

The complete reproducible package lives in `exports/xilonai_complete_reproducible_archive.tar.gz` (with `exports/SHA256SUMS.txt` and `research_archive/environment_manifest.json`) and contains all source code (`src/`, `lean/`, `scripts/`, `tests/`, `docs/`, `server.ts`, `package.json`, `package-lock.json`, `tsconfig.json`), certificates, `xilon-omxf/v1` exports, and experimental reports without touching any external Kernel repository.

## 5. Stage 5 Autonomous Mathematical Research & Open Exchange (`xilon-omxf/v1`)

- `lean/XilonaiResearchTheorems.lean` — Additional universal (`∀`) Lean 4.14.0 (`Init`, zero `sorry`/`axiom`) theorems discovered and verified:
  - `XilonaiResearch.validChain_hamming_le_two_pow_nondoublings`: universal bound $H(x) \le 2^{\text{nonDoublingSteps}}$ for arbitrary valid addition chains.
  - `XilonaiResearch.tseitin_odd_charge_unsat_universal`: universal unsatisfiability for finite `Nodup` loop-free graphs with odd charge sum.
  - `XilonaiResearch.cg_rounding_sound_universal`: Chvátal–Gomory integer rounding soundness (`Int.le_ediv_of_mul_le`).
  - `XilonaiResearch.erdos_straus_mod4_eq2_universal`, `mod8_eq5_universal`, `mod24_eq17_universal`: unbounded parametric residue-class covering identities.
- `src/core/symbolicRewriteAndEGraph.ts` — E-Graph equality saturation, Buchberger Gröbner Basis over $\mathbb{Q}$, Fourier–Motzkin QE ($\mathbb{Q}$), 1-var Cooper Presburger arithmetic, exact linear recurrence identification, and automated Lean 4 mathematical induction.
- `src/core/multiDomainResearch.ts` — Pluggable multi-domain research modules (Number Theory / Erdős–Straus, Ramsey & Schur via `CaDiCaL 3.1.0` + `drat-trim` + C++17, Extremal Girth-5 Graphs, Generalized Collatz $3x+1$ / $5x+1$ cycle discovery, and Boolean Circuit ANF / Markov $b(f)$).
- `src/core/theoremDependencyAndAdaptiveLab.ts` — Acyclic theorem dependency DAG (`TheoremDependencyGraph`), tight-budget failure-cause analysis, missing-lemma hints, duplicate-failure deduplication, strategy switching, and minimal hypothesis ablation.
- `src/core/internationalToolsAudit.ts` — Live audit of 13 international provers/CAS/SAT/SMT tools (verifying exact versions and licenses where installed, transparently flagging uninstalled tools) and TPTP FOF emission.
- `src/core/universalOpenExchangeFormat.ts` & `docs/OPEN_EXCHANGE_FORMAT_V1.md` — Language-independent open exchange format (`xilon-omxf/v1`) with SHA-256 sealing and structural validation.
- `src/core/autonomousResearchLab.ts` — Checkpointed 10-stage autonomous discovery lab (`research_archive/SCIENTIFIC_DISCOVERY_REPORT.md` / `.json`, `research_archive/xilon_open_exchange_v1.json`).
- New REST endpoints: `/api/research/tools-audit`, `/api/research/lean-research-theorems`, `/api/research/autonomous-lab`, `/api/research/multi-domain`, `/api/research/formal-prove`, `/api/research/omxf`, `/api/research/omxf/validate`.

## 6. Etapa 6 — Original Mathematical Discovery Campaign & Full Lean 4 Audit

- **Full Formal Audit (`src/core/leanTheoremAudit.ts`)**: Audits all 101 Lean 4.14.0 theorems (`22` in `XilonaiEngineRules.lean` + `24` in `XilonaiResearchTheorems.lean` + `55` new in `XilonaiEtapa6Theorems.lean`) via live `#print axioms`, confirming zero `sorry` and zero custom axioms, and transparently documenting semantic scope notes (such as 1D scalar Farkas vs external rational multi-row verification and Stage 5 `Egyptian3` positivity upgrades).
- **`lean/XilonaiEtapa6Theorems.lean` (`Init`-only, 55 theorems)**:
  - **Priority 1 (Sierpiński $5/n$ & Erdős–Straus $4/n$)**: `sierpinski_5n_complete_mod1260_reduction` (universal constructive reduction with strict positivity `0 < x, y, z` for all $n \ge 3, n \not\equiv 1 \pmod{1260}$ via 9 R1/R2 polynomial rules) and `erdos_straus_mod24_eq17_egyptian3`.
  - **Priority 2 (Proof Complexity)**: `tseitin_subgraph_cut_parity_invariant` (universal BSW boundary cut-parity invariant over arbitrary loop-free multigraphs and odd-charge subsets $S$) and `cyclic_tseitin_nonzero_charge_unsat_universal` (Tseitin unsatisfiability generalized from $\mathbb{F}_2$ to arbitrary $\mathbb{Z}_m$, $m \ge 2$).
  - **Priority 3 (Non-Star Addition Chains)**: `spdr_doubling_prefix_reuse`, `spdr_nonstar_scholz_criterion`, and `spdr_nonstar_12509_family` (constructive zero-deficit lifting for Clift's non-star $n = 12509$ and infinite family $12509 \cdot 2^k$).
- **Discovery, Registry & Manuscripts**:
  - `src/core/literatureAndDirections2026.ts` — Dec 2026 primary literature audit & 8-direction triage (3 priority directions selected).
  - `src/core/discoverySearchesEtapa6.ts` — Autonomous covering & Legendre $(-5/p)$ obstruction searches (`mod 1260` & `mod 278460`), BSW cut-width vs CaDiCaL/Kissat/CDCL/Gauss measurements, and SPDR multi-branch counterexamples.
  - `src/core/originalityRegistryAndManuscripts.ts` & `research_archive/manuscripts/` — 5-tier Scientific Originality Registry + 3 preliminary manuscripts (`ETAPA6_SCIENTIFIC_REPORT.md` / `.json`).
  - REST endpoints: `/api/research/etapa6-audit`, `/api/research/etapa6-campaign`, `/api/research/etapa6-manuscripts`.
## 7. Etapa 7 — General Mathematical Theorems, Discrepancy Elimination & Independent Manuscript Audit

- **`lean/XilonaiEtapa7Theorems.lean` (`Init`-only, zero `sorry`, standard Lean core axioms only)**:
  - **Sierpiński $5/n$ mod $278460$ & Impossibility**: `sierpinski_5n_mod1260_eq1_mod278460_reduction` (15 universal affine rules covering `150/192` coprime classes in $n \equiv 1 \pmod{1260}$ and `55,254/55,296 = 99.9240%` mod $278460$, isolating the exact `42`-class core $\text{Core}_{13} \times \text{Core}_{17}$), `sierpinski_n_eq1_impossible`, `sierpinski_mod1_no_r1_r2_covering`, and `sierpinski_linear_pair_remainder_nonpos`.
  - **General BSW Width Lower Bound & $\mathbb{Z}_m$-Tseitin**: `bsw_cyclic_tseitin_width_lower_bound` (end-to-end proof for arbitrary connected loop-free graphs $|V| \ge 2$, arbitrary modulus $m \ge 2$, and arbitrary 2-premise semantic refutations), `resolution_bsw_width_lower_bound` (Boolean CNF Resolution bridge), and `farkas_multi_row_unsat_universal` (full multi-row Farkas duality).
  - **Constructive SPDR Compiler $\forall k \ge 0$**: `spdr_compile_valid_and_exact`, `spdr_universal_doubling_extension`, and `spdr_clift12509_all_k` under strict in-bounds `ValidAddList` (`i < p ∧ j < p`, eliminating the `getD` loophole), aligned honestly with Knuth (1969), Hansen (1959), and Clift (2005/2011, smallest non-Hansen $n = 5{,}784{,}689$).
  - **Zero Unresolved Semantic Discrepancies**: Upgrades Stage 5 `erdos_straus_mod4_eq2_egyptian3` and `erdos_straus_mod8_eq5_egyptian3` with explicit `0 < x, y, z`, separates `CENTRAL_THEOREM` vs `HELPER_LEMMA` across all 4 Lean modules, and resolves all 4 prior audit discrepancies (`unresolvedDiscrepanciesCount === 0`).
- **Discovery, Campaign & Independent Manuscript Auditor**:
  - `src/core/discoverySearchesEtapa7.ts`, `src/core/etapa7DiscoveryCampaign.ts`, `src/core/originalityRegistryAndManuscripts.ts` (`auditManuscriptsAgainstArtifacts` auditing all 6 manuscripts against live Lean `#print axioms` and exact numerical artifacts).
  - REST endpoints: `/api/research/etapa7-audit`, `/api/research/etapa7-campaign` (`GET/POST`), `/api/research/etapa7-manuscripts`.

## 8. Etapa 8 — Adversarial Semantic Audit (288 Lean 4 Theorems), Sierpiński $k \ge 1$ Correction & Original Research

- **Complete Independence**: 100% independent of any external Kernel or XILON PROOF ENGINE repository; exports remain OMXF-v1 (`research_archive/xilon_open_exchange_v1.json`) SHA-256 sealed.
- **`lean/XilonaiEtapa8Theorems.lean` (`Init`-only, 77 new theorems → **288 total** across 5 Lean files, zero `sorry`, zero custom axioms)**:
  - **Sierpiński Domain Fix ($k \ge 1, n \ge 2$) & 3 Infinite-Prime Families**: Retracts the Stage 7 $k=0$ ($n=1$) overclaim in `sierpinski_mod1_no_r1_r2_covering`; proves genuine $\forall k \ge K_0$ ($K_0=1, n \ge 2$) polynomial impossibility for all $\mathbb{N}[k]$ (`sierpinski_mod1_no_nonneg_poly_covering_ge`) and $\mathbb{Z}[k](c_0 \ne 0)$ (`sierpinski_mod1_no_int_poly_nonzero_const_covering_ge`) via `intPoly_eq_all_of_all_ge`; marks arbitrary functions and pole-cancelling $\mathbb{Z}[k]$ ($P(0)=Q(0)=0$) on $k \ge 1$ explicitly as an **OPEN PROBLEM**; proves 3 infinite-prime families covering Core42 subclasses (`sierpinski_5n_inf_family1_mod4_eq3`, `family2_mod5_eq3`, `family3_mod5_eq4`).
  - **BSW Tree-Like Size–Width & Rational Farkas**: Proves Ben-Sasson–Wigderson (2001) tree-like size–width (`bsw_treelike_size_width_lower_bound`: `2 ^ (W - w₀) ≤ 2 * p.leaves`), multi-row exact rational Farkas soundness (`farkas_rational_certificate_soundness`), and full constructive 1D Farkas Lemma of the Alternative over $\mathbb{Q}$ (`farkas_1d_complete_alternative_Q`).
  - **Strict In-Bounds Addition-Chain Bounds**: Eliminates the Stage 5 `getD` loophole under strict `ValidAddList` (`validAddList_exponential_upper_bound`, `validAddList_hamming_le_two_pow_nondoublings_strict`, `validAddList_append_doublings_universal`).
- **Exhaustive Adversarial Audit & 7-Verifier Research**:
  - `src/core/adversarialLeanAuditEtapa8.ts`: Individual semantic audit + live `#print axioms` + DFS cycle check of all **288** theorems (`research_archive/etapa8_adversarial_theorem_registry.json`).
  - `src/core/discoverySearchesEtapa8.ts`: Triple-verified (BigInt + `Z3 4.8.12` + `cvc5 1.5.0`) smallest prime witnesses for all **42/42** Core42 classes, 7-prime modular lifting, exact small-step distribution & DAG canonical reduction (`n=1..256`), and 7-verifier Proof Complexity separation study (explicitly linked to Relativization, Natural Proofs, and Algebrization).
  - `src/core/etapa8DiscoveryCampaign.ts` & `docs/REPRODUCTION_ETAPA8.md`: Generates `manuscript_07..09`, patches `manuscript_04`, verifies **9/9** manuscripts with `0` discrepancies, updates OMXF v1 SHA-256 seal, and reports strictly honest `BINGO INTERMEDIAR`.
  - REST endpoints: `/api/research/etapa8-audit`, `/api/research/etapa8-campaign` (`GET/POST`), `/api/research/etapa8-manuscripts`.

## 9. Etapa 9 — Mathematical Consolidation, Adversarial Hardening, Individual `#print axioms` Audit (306 Theorems) & Original Research

- **Independent Audit Defects Fixed (`research_archive/etapa9_fixed_bugs_registry.json`)**:
  - Strict canonical integer & DIMACS/DRAT/LRAT parsing (rejects `"00"`, `"-0"`, leading zeros, unsafe JS integers, duplicate LRAT IDs, and corrupted post-`⊥` trailing syntax) across TypeScript (`cdclSolver.ts`, `dratLratEngine.ts`) and recompiled C++17 (`scripts/cpp_verifier.cpp`).
  - Exact closed-form PHP ER-DRAT complexity corrected from $O(n^3)$ to $T(n) = (3n^4+14n^3+3n^2-8n)/12 = \Theta(n^4)$ steps and $E(n) = (n^3-n)/3 = \Theta(n^3)$ extension variables, proved formally in Lean 4.
  - Strict `BigRat`/`ExactRat`, vector/matrix dimension validation, and Bland's-rule Simplex returning explicit `UNKNOWN` on budget exhaustion.
  - Full 64-char SHA-256 canonical hashes, enforced `maxPhasesPerRun`, structured `verdict` fields eliminating prose scraping, and mandatory independent certificate re-verification on DAG cache hits with automatic retraction on corruption.
- **Massive Independent Adversarial Campaign (`tests/etapa9AdversarialMassiveSuite.ts`)**: **697/697** checks passed across **12/12** subsystems cross-verified against `CaDiCaL 3.1.0`, `Kissat 4.0.4`, `drat-trim`, `lrat-check`, `Z3 4.8.12`, `cvc5 1.5.0 --check-proofs`, `cpp_verifier (C++17)`, and `Python 3 fractions.Fraction`.
- **Exhaustive Individual `#print axioms` Audit (`src/core/leanIndividualAxiomsAuditEtapa9.ts`)**: All **306** public theorems across all **6** Lean 4.14.0 modules (**52 central**: 41 prior + 11 new compact Etapa 9 central theorems in `lean/XilonaiEtapa9Theorems.lean`) compiled cleanly with `0 sorryAx` and `0` custom axioms.
- **Original Research & Autonomous Lab (`src/core/adaptiveAutonomousResearcherEtapa9.ts`, `src/core/etapa9ConsolidationCampaign.ts`)**:
  - **Sierpiński $5/n$ over full $\mathbb{Z}[k]$**: Removes $\mathbb{N}[k]$ and $c_0 \neq 0$ restrictions (Type III impossibility, Type II linear sandwich & constant-factor exclusion, $k$-adic unique-maximum impossibility, necessary pole-cancellation $P_1(0)+Q_1(0)=0$, Type I Bézout reduction) plus new infinite constructive family $d \equiv 4 \pmod 9$ (7/42 Core42 smallest primes triple-verified).
  - **Proof Complexity**: Formal Lean 4 Fourier ($\pm 1$) Tseitin collapse vs Boolean $\{0,1\}$ PC($\mathbb{Q}$), exact $\Theta(n^4)$ PHP ER-DRAT proof, and explicit positioning against Relativization, Natural Proofs, and Algebrization (zero speculative $P \neq NP$ claims).
  - **3rd Open Problem (Erdős Problem #1113)**: Autonomously selected, encoded in SAT/SMT (CDCL + CaDiCaL + Z3), with automatic counterexample falsification & retraction logged in `research_archive/etapa9_failed_attempts.json`.
  - **11/11 Manuscripts Audited (`0` discrepancies)**, resealed `xilon_open_exchange_v1.json`, complete reproducible ZIP (`exports/xilonai_etapa9_complete.zip`), tarball, and verified `exports/SHA256SUMS.txt`.
  - REST endpoints: `/api/research/etapa9-audit`, `/api/research/etapa9-campaign` (`GET/POST`), `/api/research/etapa9-bugs`, `/api/research/etapa9-export-zip`.
