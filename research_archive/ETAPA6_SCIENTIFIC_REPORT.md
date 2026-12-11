# XILONAI — RAPORT ȘTIINȚIFIC ETAPA 6 (CAMPANIE DE DESCOPERIRE ORIGINALĂ)

**ID Campanie:** `ETAPA6-2026-12-10T17-10-45-308Z`  
**Dată Audit & Cercetare:** 2026-12-10T17:11:18.087Z  
**Mediu Verificat:** Lean `Lean (version 4.14.0, x86_64-unknown-linux-gnu, commit 410fab728470, Release)` (fără Mathlib, `Init`-only), CaDiCaL 3.1.0, Kissat 4.0.4, Z3 4.8.12, drat-trim, lrat-check, C++17, Python 3.11.2.

---

## 1. Audit Integral al Celor 46 Teoreme Anterioare + 55 Teoreme Noi Etapa 6
- **Total teoreme auditate cu `#print axioms`:** **101**
- **Teoreme cu `sorry` / `admit`:** **0**
- **Teoreme cu axiome nestandard:** **0** (exclusiv axiome standard ale nucleului Lean 4: `propext`, `Classical.choice`, `Quot.sound`)
- **Discrepanțe semantice identificate și remediate onest în audit:**
  - **XilonaiRules.farkas_nonneg_scale_le & farkas_dual_contradiction (MODERATE)**: *Revendicare anterioară:* Certifică în Lean 4 regulile duale Farkas utilizate de solverul linear exact. | *Realitate formală:* Demonstrat doar pasul scalar 1D (y * a ≤ y * b în Int) și tranzitivitatea finală; agregarea multi-ecuație pe matrice raționale ℚ se face extern (TS ExactRat + Python Fraction). | *Remediere Etapa 6:* Documentat explicit în auditul semantic; verificarea multi-linie rămâne certificată dual TS+Python.
  - **XilonaiResearch.erdos_straus_mod24_eq17_universal (și mod4_eq2, mod8_eq5) (MINOR)**: *Revendicare anterioară:* Rezolvă clasele respective pentru fracții egiptene pozitive 4/n = 1/x + 1/y + 1/z. | *Realitate formală:* Teoremele din Stage 5 verifică egalitatea algebrică cu numitori eliminați, fără a include explicit în tipul concluziei condițiile 0 < x ∧ 0 < y ∧ 0 < z. | *Remediere Etapa 6:* Formalizat în `XilonaiEtapa6.Egyptian3` cu pozitivitate strictă explicită (`erdos_straus_mod24_eq17_egyptian3` și toate teoremele Sierpiński 5/n).
  - **XilonaiResearch.validChain_hamming_le_two_pow_nondoublings (MINOR)**: *Revendicare anterioară:* Leagă lungimea lanțului de adunare de marginea Stolarsky / pași nedublați. | *Realitate formală:* Marginea demonstrată (H(x) ≤ 2^nonDoublingSteps) este o consecință combinatorică a subaditivității Hamming, mai slabă decât teorema Stolarsky ℓ(n) ≥ λ(n) + log₂ ν(n); de asemenea runChainRev tolerează indecși out-of-bounds prin getD idx 0. | *Remediere Etapa 6:* Etapa 6 adaugă criteriul exact SPDR (`spdr_nonstar_scholz_criterion`) și investighează empiric limitele non-star față de Stolarsky.
  - **XilonaiResearch (10 leme auxiliare hw_* / kCarries_*) (MINOR)**: *Revendicare anterioară:* 24 de teoreme noi de cercetare în Stage 5. | *Realitate formală:* Din cele 24 de teoreme din XilonaiResearchTheorems.lean, 10 sunt reduplicări ale lemelor `hamming_*`/`carryCount_*` din XilonaiEngineRules.lean pentru independența fișierului. | *Remediere Etapa 6:* Separare strictă între leme auxiliare și teoreme-țintă în registrul Etapa 6.

---

## 2. Triajul Celor 8 Direcții Deschise & Selecția Top 3 Priorități (Literatură Decembrie 2026)
| Prioritate | Direcție | Scor Potrivire | Statut | Justificare Matematică |
| :---: | :--- | :---: | :--- | :--- |
| **P1** | Conjectura lui Sierpiński (5/n = 1/x + 1/y + 1/z) & Acoperiri Modulare | 10/10 | SELECTATĂ | Motorul de căutare algebrică simbolică + Lean 4 poate atât descoperi sisteme de acoperire minimale noi, cât și demonstra universal corectitudinea și pozitivitatea tuturor numitorilor (0 < x, y, z) ∀ n ≥ 3. |
| **P1** | Conjectura Erdős–Straus (4/n = 1/x + 1/y + 1/z) | 9/10 | SELECTATĂ | Cuplată nativ cu Prioritatea 1 (aceeași infrastructură diofantică `Egyptian3` și analiză de obstrucții Mordell), maximizând valoarea teoremelor comparative între k=4 și k=5. |
| **P2** | Complexitatea Demonstrațiilor: Separări CDCL/DRAT vs Gauss/CP & Invariant BSW / Tseitin ℤ_m | 10/10 | SELECTATĂ | Este chiar domeniul nativ al motorului XILONAI (CDCL + CaDiCaL + Kissat + DRAT-trim + Gauss 𝔽₂ + Polynomial Calculus + Lean 4), permițând atât teoreme universale în Lean 4 cât și experimente reproductibile exacte. |
| **P3** | Lanțuri de Adunare: Conjectura Scholz–Brauer, Lanțuri Ne-Stea & Limite Stolarsky | 10/10 | SELECTATĂ | Combină verificarea exactă BigInt, căutarea C++/TS de lanțuri optime vs lanțuri-stea, demonstrarea universală a identităților de ridicare în Lean 4 și identificarea exactă a frontierelor negative. |
| Audit | Conjectura lui Gilbreath | 3/10 | Doar Audit | Neselectată ca prioritate: gap-ul față de frontiera mondială (1.5 × 10^15) și instrumentarul analitic (teoria analitică a numerelor / Cramér) fac improbabil un rezultat nou competitiv cu un motor SAT/Lean. |
| Audit | Teoria Ramsey & Numere Schur (R(5,5), S(5)) | 5/10 | Doar Audit | Neselectată ca prioritate: doborârea R(5,5) sau S(5) necesită luni/ani de cube-and-conquer distribuit pe mii de nuclee CPU; păstrată doar pentru benchmark și audit de reproducere. |
| Audit | Teoria Grafurilor Extremale: ex(n; {C3, C4}) (girth ≥ 5) | 4/10 | Doar Audit | Neselectată ca prioritate: fără un generator masiv de grafuri canonice nauty/plantri cu spargere de izomorfism la scară HPC, atacarea n ≥ 35 nu este realistă într-o sesiune locală. |
| Audit | Teoria Structurală a Numerelor (Collatz generalizat ax+1, cicluri modulare) | 4/10 | Doar Audit | Neselectată ca prioritate: utilă ca instrument de diagnostic al ciclurilor modulare și rezultatelor negative (cicluri găsite imediat pentru 5x+1), dar fără o lemă nouă competitivă pentru 3x+1. |

---

## 3. Rezultatele Principale pe Cele 3 Priorități
### Prioritatea 1 — Conjectura lui Sierpiński ($5/n$) & Erdős–Straus ($4/n$)
- **Acoperire Mod 1260:** **287/288** clase coprime acoperite (**99.6528%**) prin doar **9 reguli polinomiale R1/R2**, formalizate universal cu pozitivitate strictă ($0 < x, y, z$) în `XilonaiEtapa6.sierpinski_5n_complete_mod1260_reduction`. Singura clasă coprimă rămasă neacoperită este $n \equiv 1 \pmod{1260}$.
- **Extensie & Obstrucții Pătratice Mod 278460:** Descoperite familiile noi `145k+16`, `145k+71` (din $n^2 \equiv -5 \pmod{29}$) și `23940k+22681` (R2 $w=4$); caracterizate obstrucțiile Legendre $(-5/p) = -1$ pentru $p \in \{11,13,17,19,31\}$.
- **Upgrade Erdős–Straus:** `erdos_straus_mod24_eq17_egyptian3` garantează acum explicit $0 < x \land 0 < y \land 0 < z$.

### Prioritatea 2 — Proof Complexity: Invariant BSW & Tseitin Generalizat $\mathbb{Z}_m$
- **Teorema Universală BSW (`tseitin_subgraph_cut_parity_invariant`):** Orice submulțime $S$ cu paritate impară a sarcinilor forțează paritate impară a tăieturii de frontieră $\partial(S)$ pe orice graf fără bucle.
- **Tseitin peste $\mathbb{Z}_m$ (`cyclic_tseitin_nonzero_charge_unsat_universal`):** Demonstrat în Lean 4 pentru $\forall m \ge 2$ și verificat exhaustiv pentru $m \in \{2,3,5,7\}$ pe $C_4$, respectiv comparat cu CaDiCaL, Kissat și Gauss $\mathbb{F}_2$ pe Ladder 6v, Circulant 8v și Twisted Chordal 10v/12v.

### Prioritatea 3 — Lanțuri de Adunare Ne-Stea: Criteriul SPDR
- **Lanț optim ne-stea $n = 12509$ (17 pași):** `1 -> 2 -> 4 -> 8 -> 16 -> 17 -> 32 -> 64 -> 128 -> 256 -> 512 -> 1024 -> 1041 -> 2082 -> 4164 -> 8328 -> 12492 -> 12509` (găsit prin C++ IDA* și verificat Kummer BigInt).
- **Ridicare SPDR fără deficit:** Partajarea prefixului la bifurcația $16 \to \{17, 32\}$ reduce dublările de la $12509$ ($+1$) la **$12508 = n - 1$ ($0$ exces)** pentru întreaga familie infinită $12509 \cdot 2^k$ (`spdr_nonstar_12509_family`).
- **Contraexemple de strângere:** Ridicările naive ne-fuzionate ale DAG-urilor `[1,2,3,4,5,8,9,13]` ($+3$) și `[1,2,4,5,8,10,11,21]` ($+1$) confirmă necesitatea ipotezei SPDR.

---

## 4. Registrul de Originalitate Științifică (5 Categorii) & Manuscrise
| ID | Contribuție | Categorie Originalitate | Manuscris Generat |
| :--- | :--- | :--- | :--- |
| ET6-REG-01 | Reducere Constructivă Sierpiński 5/n mod 1260 (9 Reguli R1/R2) & Obstrucții Pătratice mod 278460 | `EXTENSIE_REZULTAT_CUNOSCUT` | `research_archive/manuscripts/manuscript_01_sierpinski_5n_mod1260_mordell.md` |
| ET6-REG-02 | Invariantul Universal de Tăietură BSW și Generalizarea Tseitin peste Grupul Ciclic Z_m | `TEOREMA_DEMONSTRATA_ORIGINALITATE_AUDITATA` | `research_archive/manuscripts/manuscript_02_bsw_cut_parity_cyclic_tseitin_zm.md` |
| ET6-REG-03 | Criteriul SPDR (Shared-Prefix Doubling Reuse) pentru Lanțuri de Adunare Ne-Stea și Familia 12509·2^k | `CONTRIBUTIE_POTENTIAL_ORIGINALA` | `research_archive/manuscripts/manuscript_03_spdr_nonstar_addition_chains.md` |
| ET6-REG-04 | Cicluri Netriviale în Sistemele Collatz 5x+1 (x_0 = 13, 17) & Nucleul Mod 840 Erdős–Straus | `REDESCOPERIRE_INDEPENDENTA` | — |
| ET6-REG-05 | Verificări Empirice pe Gilbreath, Ramsey R(3,3)=6 / R(3,4)=9, Schur S(3)=13 și ex(n; {C3,C4}) | `REZULTAT_CUNOSCUT` | — |

---

## 5. Rezultate Negative și Tentative Eșuate Arhivate (`etapa6_failed_attempts.json`)
- **FAIL-SIERP-01 (Sierpiński 5/n)**: Există o acoperire unitară R1 cu c = 4 (d = 1) sau cu p ∈ {11, 13, 17, 19, 31} pentru n ≡ 1 (mod 1260). → *Concluzie:* Respins matematic: pentru c = 4 și n ≡ 1 (mod 4), x = (n+4)/5 ≡ 1 (mod 4) ⇒ nx + 1 ≡ 2 (mod 4), deci 4 ∤ nx+1; iar pentru p ∈ {11,13,17,19,31}, simbolul Legendre (-5/p) = -1 exclude soluțiile congruenței pătratice n² ≡ -5 (mod p).
- **FAIL-LEAN-01 (Formalizare Lean 4 (45k+31 & Fin 1260))**: Regula R1 `45k+31` admite o singură expresie polinomială în `Nat` fără diviziune, iar `Fin 1260` poate fi decis direct prin `decide` liniar. → *Concluzie:* Eșuat la compilarea inițială: `45k²+71k+28` necesită diviziune exactă cu 4 (demonstrată fără diviziune prin spargerea în 4 cazuri `k % 4 ∈ {0,1,2,3}`), iar `decide` pe `Fin 1260` depășea `maxRecDepth` (remediat prin factorizarea `Fin 35 × Fin 36`).
- **FAIL-AC-01 (Addition Chains (SPDR pe lanțuri ne-stea))**: Ridicarea Brauer ne-fuzionată (fără partajarea prefixului 2^u - 1) respectă automat marginea ≤ (n - 1) + r pentru orice lanț ne-stea valid. → *Concluzie:* Contraexemplu găsit: pe lanțul Clift n = 12509 ridicarea ne-fuzionată are +1 dublare exces (12509 > 12508), iar pe DAG-urile sintetice [1,2,3,4,5,8,9,13] (+3) și [1,2,4,5,8,10,11,21] (+1) suma deplasărilor ne-fuzionate depășește n - 1.
- **FAIL-COLLATZ-01 (Collatz generalizat ax + 1)**: Absența ciclurilor netriviale pentru a = 5, 7 analog cazului 3x + 1. → *Concluzie:* Contraexemplu netrivial găsit pentru 5x + 1 (cicluri pornind de la x₀ = 13 și x₀ = 17), confirmând diferența structurală față de 3x + 1 (0 cicluri netriviale detectate pentru ≤ 6 pași impari).
- **FAIL-TRIAGE-01 (Gilbreath / R(5,5) / ex(n≥35; {C3,C4}))**: Posibilitatea depășirii limitelor mondiale 2026 (Colonna 1.5×10^15, R(5,5) ∈ [43,46], ex(35)) pe resurse locale într-o singură sesiune. → *Concluzie:* Triaj metodologic: gap-ul computațional de ordin 10^11× față de frontiera actuală face nerezonabilă alocarea priorității principale fără cluster HPC dedicat; păstrate ca verificări de audit reproductibil.
