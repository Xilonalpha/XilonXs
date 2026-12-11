# XILONAI — Etapa 8: Ghid de Reproducere Independentă (Audit Adversarial & Cercetare Originală)

Acest document oferă pașii compleți, determiniști și verificabili independent pentru reproducerea integrală a rezultatelor **Etapei 8** a laboratorului **XILONAI** (100% independent de orice alt proiect extern / Kernel).

---

## 1. Cerințe de Mediu & Verificatoare Externe Reale

Toate cele **9** binare și verificatoare externe sunt executate real (zero simulări):

- `Lean 4.14.0` (`lean` — pure `Init`, zero Mathlib, zero `sorry`, zero axiome nestandard)
- `CaDiCaL 3.1.0` (`cadical`) + `drat-trim` + verificator nativ `C++17` (`xilonai_native_verifier`)
- `Kissat 4.0.4` (`kissat`)
- `lrat-check` (verificator oficial LRAT)
- `Z3 4.8.12` (`z3`)
- `cvc5 1.5.0` (`cvc5 --check-proofs`)
- `Python 3.11` (`fractions.Fraction` exact pentru certificatele Farkas peste $\mathbb{Q}$)

Verificare rapidă a mediului:

```bash
lean --version
z3 --version
cvc5 --version
cadical --version
kissat --version
python3 --version
```

---

## 2. Verificare Independentă a celor 5 Fișiere Lean 4 (288 Teoreme)

Fiecare fișier compilează standalone în `Init`-only cu cod de ieșire `0`, zero erori și zero avertismente:

```bash
lean lean/XilonaiEngineRules.lean        # 22 teoreme
lean lean/XilonaiResearchTheorems.lean   # 24 teoreme
lean lean/XilonaiEtapa6Theorems.lean     # 55 teoreme
lean lean/XilonaiEtapa7Theorems.lean     # 110 teoreme
lean lean/XilonaiEtapa8Theorems.lean     # 77 teoreme
# Total: 288 teoreme, 0 sorry, 0 axiome nestandard, 0 dependențe circulare
```

---

## 3. Rularea Campaniei Complete Etapa 8

```bash
npx tsx scripts/runEtapa8DiscoveryCampaign.ts
```

Această comandă execută real și determinist:
1. **Auditul Adversarial Exhaustiv al tuturor celor 288 de teoreme Lean 4** (compilare live + `#print axioms` pe fiecare teoremă + detecție DFS de cicluri + audit semantic individual) → `research_archive/etapa8_adversarial_theorem_registry.json`.
2. **Corecția Sierpiński ($k \ge 0$ vs $k \ge 1$) și Cercetarea Originală Core42**:
   - Separă formal imposibilitatea demonstrată pe $\forall k \ge K_0$ ($K_0 = 1, n \ge 2$) pentru toate polinoamele $\mathbb{N}[k]$ și $\mathbb{Z}[k](c_0 \ne 0)$ de **PROBLEMA DESCHISĂ** (funcții arbitrare sau $\mathbb{Z}[k]$ cu anulare de pol $P(0)=Q(0)=0$).
   - Certifică triplu (**BigInt + Z3 4.8.12 + cvc5 1.5.0**) cei **42/42** de primi minimali din nucleul $\text{Core}_{13} \times \text{Core}_{17}$ modulo $278460$ și calculează exact ridicarea modulară pe $p \in \{11, 19, 23, 29, 31, 37, 41\}$.
3. **Studiul Independent Lanțuri de Adunare (SPDR, 9 pași mici, Reducere DAG)** + **Studiul Empiric Proof Complexity & P versus NP** pe 6 benchmark-uri (Tseitin, PHP, Coloring) cu toate cele 7 verificatoare, legat explicit de barierele Relativization (1975), Natural Proofs (1997) și Algebrization (2009).
4. **Registrul de Originalitate pe 7 Niveluri**, actualizarea manuscrisului `04`, generarea manuscriselor `07`, `08`, `09` și auditul independent al tuturor celor **9/9** manuscrise (`0` discrepanțe) → `research_archive/etapa8_manuscript_audit.json`, `research_archive/ETAPA8_SCIENTIFIC_REPORT.md/.json`, `research_archive/etapa8_failed_attempts.json`.
5. **Resigilarea SHA-256 a arhivei OMXF v1** → `research_archive/xilon_open_exchange_v1.json`.

---

## 4. Rularea Tuturor celor 6 Suite de Teste Automate

```bash
npx tsx tests/etapa8DiscoverySuite.ts
npx tsx tests/etapa7DiscoverySuite.ts
npx tsx tests/etapa6DiscoverySuite.ts
npx tsx tests/stage5AutonomousResearchSuite.ts
npx tsx tests/stage4OriginalitySuite.ts
npx tsx tests/engineRegression.test.ts
```

---

## 5. Verificarea Integrității Arhivei Reproductibile

```bash
sha256sum -c exports/SHA256SUMS.txt
```

Toate artefactele (cod sursă, 5 fișiere Lean 4, 9 manuscrise, registre JSON, certificate și rapoarte negative) sunt arhivate în `exports/xilonai_complete_reproducible_archive.tar.gz`.
