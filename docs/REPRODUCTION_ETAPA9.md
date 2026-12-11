# XILONAI — ETAPA 9 Independent Reproduction & Verification Guide

This guide enables any external auditor to independently reproduce every build, C++17 verifier binary, Lean 4.14.0 `#print axioms` check, 697-check adversarial campaign, original research calculation, manuscript audit, and cryptographic archive checksum of **XILONAI Etapa 9** without any external Kernel dependency.

## 1. Environment & Installed External Verifiers

Verify all installed independent mathematical verification tools:
```bash
node -v
lean --version
cadical --version
kissat --version
z3 --version
cvc5 --version
g++ --version
python3 --version
which drat-trim lrat-check
```

## 2. Recompile the Hardened Native C++17 Verifier

```bash
g++ -O2 -std=c++17 scripts/cpp_verifier.cpp -o scripts/cpp_verifier
```

## 3. Independently Compile All 6 Lean 4.14.0 Modules (311 Public Theorems, 57 Central)

```bash
lean lean/XilonaiEngineRules.lean
lean lean/XilonaiResearchTheorems.lean
lean lean/XilonaiEtapa6Theorems.lean
lean lean/XilonaiEtapa7Theorems.lean
lean lean/XilonaiEtapa8Theorems.lean
lean lean/XilonaiEtapa9Theorems.lean
```
All 6 modules compile cleanly under pure `Init` with `0 sorry` and `0` custom axioms.

## 4. Run the Massive Independent Adversarial Test Campaign (697 Checks / 12 Subsystems) & Extension Suite (Parts A–F)

```bash
npx tsx tests/etapa9AdversarialMassiveSuite.ts
npx tsx tests/etapa9ExtensionSuite.ts
```
Output artifacts: `research_archive/etapa9_massive_test_results.json`, `research_archive/etapa9_extension_test_results.json`.

## 5. Run the Complete Etapa 9 Consolidation, Individual `#print axioms`, Adaptive Research & Manuscript Audit Campaign

```bash
npx tsx scripts/runEtapa9Campaign.ts
npx tsx tests/etapa9DiscoverySuite.ts
```
Generated and verified artifacts:
- `research_archive/etapa9_fixed_bugs_registry.json` (11 verified audit fixes)
- `research_archive/etapa9_massive_test_results.json`
- `research_archive/etapa9_extension_test_results.json`
- `research_archive/etapa9_lean_individual_axioms_audit.json`
- `research_archive/etapa9_failed_attempts.json`
- `research_archive/etapa9_bibliography_verified.json`
- `research_archive/etapa9_manuscript_audit.json`
- `research_archive/sierpinski_core42_all42_solutions.json` (all 42/42 Core42 triple-verified individual solutions)
- `research_archive/sierpinski_mod278460_rule_certificates.json` (all 55,296 coprime classes & polynomial rule certificates)
- `research_archive/sierpinski_laurent_and_families_report.json` (exact `99.982205%` verification, infinite divisor families, complete `Z[k]` Laurent / `G*H=5Q^2` analysis)
- `research_archive/ETAPA9_VS_ETAPA8_DIFF_REPORT.md` & `.json`
- `research_archive/manuscripts/manuscript_10_etapa9_sierpinski_zk_obstructions_and_audit.md`
- `research_archive/manuscripts/manuscript_11_etapa9_proof_complexity_pc_fourier_and_autonomous_lab.md`
- `research_archive/ETAPA9_SCIENTIFIC_REPORT.md` & `.json`
- `research_archive/xilon_open_exchange_v1.json` (OMXF v1 resealed SHA-256)

## 6. Re-run Prior Stage Regression Suites (Stages 1–8 Preserved 100%)

```bash
npx tsx tests/engineRegression.test.ts
npx tsx tests/stage4OriginalitySuite.ts
npx tsx tests/stage5AutonomousResearchSuite.ts
npx tsx tests/etapa6DiscoverySuite.ts
npx tsx tests/etapa7DiscoverySuite.ts
npx tsx tests/etapa8DiscoverySuite.ts
npx tsx tests/advancedVerificationSuite.ts
```

## 7. Verify Reproducible ZIP / Tarball Archives & SHA-256 Checksums

```bash
sha256sum -c exports/SHA256SUMS.txt
python3 -c "import zipfile; z=zipfile.ZipFile('exports/xilonai_etapa9_complete.zip'); assert z.testzip() is None; print('ZIP_OK', len(z.namelist()))"
```
