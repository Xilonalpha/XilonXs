# XILONAI MVP 0.2 — Studio integrat

Un singur produs local, pe baza arhivei **XILONAI_MVP_0.2_integrat**. Nucleul original, comenzile existente și modulul FIR rămân. Nu este Filter Studio și nu este un al doilea produs.

## Pornește

Din directorul xilonai_mvp:

    python3 run.py studio

Deschide http://127.0.0.1:8779 în browserul de pe același calculator. În Termux, rulează Python și deschide aceeași adresă în browserul telefonului. Opțional: alt port cu --port. Nu folosi forward public: acesta este un instrument local, nu un serviciu multiutilizator.

Motorul CSV și lotul FIR funcționează cu Python 3.10+ fără pachete externe. Exemplul CSV produce un conflict explicit, iar raportul JSON poate fi salvat. Cu Lean configurat se generează, compilează și auditează o propoziție Lean nouă pentru acel caz. Pentru automatizare fără interfață, folosește:

    python3 run.py verify schedule
    python3 run.py verify schedule-lean examples/feasible.csv
    python3 run.py verify integer
    python3 run.py verify resolution
    python3 run.py verify allagan
    python3 run.py verify binomial
    python3 run.py verify clift-scope
    python3 run.py verify clift

Intrările CSV pot fi lipite în interfață; schema este rule,lhs,rhs,max_gap și exprimă lhs−rhs≤max_gap. Pentru „Inegalități întregi”, JSON-ul are dimension și rows; fiecare rând are coeficienții întregi, apoi termenul din dreapta. Pentru CNF, vezi examples/resolution.json. Acest motor verifică refutări furnizate, nu caută orice demonstrație.

## Ce s-a unit efectiv

| Sursă | Unde apare în Studio | Ce se verifică |
| --- | --- | --- |
| MVP 0.2 integrat | CSV, FIR | Martor fezabil sau conflict explicit; lotul FIR rămâne exemplu tehnic. |
| xilonaimate, 2b85896 | Inegalități întregi și replay binomial | Solver exact fără plafon finit al variabilelor, dovadă reluată; certificat binomial pentru familia proprie restrânsă. |
| XilonXs, 50c83ab | CNF și statutul dovezilor | Verificator de rezoluție și clasificator epistemic original. Rezultatul unei rulări CSV poate trece apoi prin Lean și clasificatorul XilonXs. |
| Cercetarea Allagan | Lemă Lean | Compilarea sursei fixate GlobalLightGate.lean și citirea listei exacte de axiome pentru global_zero_run. Se folosesc dependențe precompilate compatibile și de încredere. Nu este recompilarea generală a Conjecturii 8.1. |
| Neill Clift, extern | Referință și domeniu condiționat | Două verificări separate ale apartenenței la clasa star dintr-un registru istoric. Nicio ramură proprie nu folosește teorema lui Clift și nu primește credit din acel rezultat. |

Toate emit același tip de raport: motor, statut, domeniu, hash de intrare și dovadă sau motivul lipsei ei. UI nu atribuie FORMALLY_VERIFIED pentru un raport parțial sau pentru un simplu link extern. Nu s-au integrat toate fișierele ori toate demonstrațiile din fiecare proiect.

## Conectează motoarele opționale

Nu se descarcă, nu se publică și nu se execută automat repository-uri primite ca date. Configurează doar checkout-uri proprii, de încredere, cu versiunile indicate. Sursele upstream nu sunt redistribuite în această arhivă.

    export XILONAIMATE_ROOT="/cale/catre/xilonaimate"
    export XILONXS_ROOT="/cale/catre/XilonXs"
    export XILON_LEAN="/cale/catre/lean-4.33.1/bin/lean"
    export XILON_ALLAGAN_ROOT="/cale/catre/proiectul-Allagan"
    export XILON_CLIFT_LEDGER="/cale/catre/registul-istoric/registru.csv"
    python3 run.py studio

- XilonXs: Node 24, care poate încărca module TypeScript fără a compila interfața întregului repo. Executorul folosește exact cele două surse fixate prin hash Git, la 50c83aba7e3a8cd277486797cd32c5f1d73dc9e2. Poți seta XILON_NODE la o altă cale pentru Node 24.
- xilonaimate: rutele verifică hash-uri pentru linear.py, certificatul și verificatorul binomial și cele trei fișiere de clasificare din xilon_external_replay/. Pentru Clift, registrul este cel istoric cu SHA-256 2f9d053f656d208294adcc444463eb5c4210e49a68522bf7ebfeb01f562f8740, 30.639 intrări. Un CSV diferit nu este confundat cu același instantaneu.
- Allagan: sursa exactă GlobalLightGate.lean are SHA-256 740fbf48c7b7cd7c200adf21d230691c47daef37f6270579c7e53c9e6a51fd2e. Sunt necesare obiectele compatibile în .proof și Lean 4.33.1. Pentru dependențe, se folosesc căile de build din .lake/packages ale proiectului; la nevoie setează XILON_LEAN_PATH la căile corecte, separate cu două puncte.
- Rutele care nu găsesc motorul sau datele nu pretind succes. CSV și FIR continuă să funcționeze fără Node/Lean. Importurile Lean ale dosarului Allagan nu se amestecă cu cele ale lui Clift.

## Teste și primul caz de utilizare

    python3 run.py test

Testul integrat cu toate căile configurate este documentat în unified-integration.log; fără motoarele opționale, testele lor sunt marcate sărite, nu trecute. receipts/ conține rezultate verificate efectiv pentru exemplele acestei livrări, nu înlocuiește rularea proprie.

Prima funcție demonstrabilă unui client: încarcă reguli incompatibile, primește exact lista care produce contradicția și o dovadă care poate fi verificată separat. Cercetarea validează componentele tehnice; nevoia de piață și venitul nu sunt încă validate. Nu s-a modificat GitHub și nu s-a publicat sau trimis nimic către terți.

## Completări integrate din edițiile extinsă, afină și Symbolic Shifts

Pornirea este neschimbată: `python3 run.py studio`, apoi `http://127.0.0.1:8779`. Poți rula și din terminal:

    python3 run.py verify sparse
    python3 run.py verify diophantine
    python3 run.py verify affine
    python3 run.py verify shifts
    python3 run.py verify shifts-start
    python3 run.py verify shifts-resume

- **Aritmetică binară rară.** Compară două implementări pentru semn; calculează și ponderea Hamming când coeficienții sunt nenegativi. Exemplul are un decalaj de 10^12 fără alocarea acelui număr dens.
- **Bézout/diofantic.** Un martor întreg sau un certificat de imposibilitate prin divizibilitate, pentru o singură ecuație. Exemplul: 6x+10y=7.
- **Sisteme afine.** Produce un punct și direcțiile soluțiilor întregi sau o contradicție. Când e disponibil solverul xilonaimate, verifică separat fezabilitatea folosind perechi de inegalități. Baza rețelei rămâne verificată prin reluarea aceluiași algoritm, nu printr-o a doua demonstrație independentă de completitudine.
- **Exponenți simbolici.** Reutilizează separarea blocurilor, solverul exact și mecanismul de reluare din xilonaimate. Poți obține direct ponderea posibilă, sau alege «Salvează frontiera simbolică», apoi «Reia această frontieră». Dacă ai salvat raportul pe disc, copiază obiectul `evidence.resume_input` în modul «Reia frontiera simbolică». Din terminal, transmite un fișier JSON cu acel obiect după numele motorului. Cele două pachete sunt rezolvate consecutiv, verificate separat și reunite; nu pretindem rulare distribuită pe mai multe mașini.

Primele trei motoare rulează fără instalări noi. Pentru cele simbolice, configurează `XILONAIMATE_ROOT` la checkout-ul fixat descris mai sus. Studio verifică hashurile pentru `linear.py`, `separation.py` și `xilon_checkpoint_core.py` înainte de a le folosi. Succesul unei operații simbolice înseamnă că arborele a fost reluat complet, nu doar că am primit un rezultat de la solver. `UNRESOLVED` înseamnă frontieră deschisă sau limită de resurse, nu verdict matematic.

Documentele originale ale ramurilor sunt în `branches/`, iar dovezile noilor exemple în `receipts/`. Nicio ramură Lean sau clasificare Clift nu a fost modificată.

## Motoare XilonXs

Vezi `branches/XILONXS-INVENTAR.md` pentru cele două integrări executate și modulele identificate, dar încă neintegrate.

## Release reunificată: Studio + massive + certified

Aceasta este o singură distribuție Studio. S-au păstrat motoarele anterioare, iar modulele noi funcționează în aceeași interfață, cu același format de raport. `research/allagan/` păstrează dosarul din arhiva certified, nu schimbă enunțurile și nu pretinde recompilarea tuturor lemelor Lean.

### Ce poți face nou

- **Trasee minime și registru local.** Modulul Graf verifică distanțele prin inegalități de muchii și martori de traseu. Doar «+ salvare SQLite» persistă rezultatul local. Politica implicită nu înregistrează cererile celorlalte moduri. Din terminal rămâne disponibil `python3 run.py job examples/graph-job.json jobs.sqlite`.
- **Calcule cu reluare.** Încarcă un job `bounded` sau `orchestrate`. Dacă bugetul se termină, starea `UNRESOLVED` include datele necesare reluării. Pentru un certificat revendicat, operațiile `verify-bounded` și `verify-exact-certificate` recitesc dovezile. Orchestratorul Studio încearcă întâi un certificat explicit, apoi caută într-o cutie finită cu checkpoint.
- **Certificate întregi explicite.** Tăieturile prin rotunjire după cmmdc și combinațiile liniare pozitive sunt verificate prin refacerea fiecărui rând. De exemplu, sistemul 2x≤1 și −2x≤−1 dă contradicție în trei pași. Pentru eliminarea fără cutie rămâne valabil: eșecul căutării nu dovedește fezabilitatea.
- **Structură.** Polinoame rare, permutări de variabile, pozițiile biților după transport, grafuri funcționale și numărători Burnside. Exemplul 506 se referă la tipuri de conjugare ale grupului pentru n=5, q=4, nu la numărul tuturor completărilor Allagan.
- **SAT extern.** În Studio, alege LRAT sau DRAT și furnizează JSON cu `format`, `cnf` (DIMACS în text) și `proof` (text, nu binar). Exemplu: `python3 run.py verify sat-lrat examples/sat-lrat.json`. Folosește `XILONXS_ROOT` ca la celelalte module XilonXs. Opțional setează `XILON_LRAT_CHECK` și `XILON_DRAT_TRIM` către executabilele locale, cu căi absolute. Cu un singur verificator raportul este `VERIFIED_LOCAL`; confirmarea din două verificatoare este `CERTIFIED`. Dacă verdictul diferă apare `CHECKERS_DISAGREE`, fără credit automat.

### O limitare reală, nu un succes ascuns

Pe exemplele upstream `example-4-vars` și `example-5-vars` ambele formate trec ambele verificatoare. Pe `uuf-30-1` versiunea LRAT este acceptată de `lrat-check`, dar XilonXs refuză un hint pozitiv înaintea blocului RAT (pasul 134). Studio raportează dezacordul, nu certifică veridicitatea pe baza unui singur răspuns în acest caz. Nu s-au importat binarele, sursele sau exemplele upstream în distribuție; pentru reproducere se pot descărca de la [commitul fixat al verificatoarelor](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985). Formatul este descris în [Efficient Certified RAT Verification](https://arxiv.org/abs/1612.02353).

### Unde îl găsești

Pornire neschimbată: `python3 run.py studio`, apoi `http://127.0.0.1:8779`. Noul lot cu grafuri, combinatorică și certificate întregi funcționează doar cu Python. LRAT/DRAT cer XilonXs și Node, iar a doua verificare cere executabilele menționate. `branches/` păstrează documentele și identificatorii arhivelor de intrare. `receipts/` conține rapoartele reale ale exemplelor. Nu s-a modificat GitHub.

## Comparația regulilor înainte/după — primul flux aplicat

Din Studio, alege «Compară regulile înainte / după» și lipește cele două versiuni CSV. Același format ca la verificatorul de planificare. Studio verifică fezabilitatea fiecărui set și implicația în ambele sensuri. Un martor este un plan valid în versiunea sursă, care încalcă o regulă din cealaltă versiune. Lista nu încearcă să enumere toate planurile care și-au schimbat statutul.

    python3 run.py studio
    python3 run.py verify rule-diff
    python3 run.py verify rule-diff-replay

Pentru a verifica ulterior un raport, copiază obiectul `evidence.replay_input` în modul «Verifică raportul de schimbare», sau folosește butonul din rezultat. Checkerul reface exact domeniul fiecărei întrebări, verifică martorii și contradicțiile și refuză o verificare lipsă. Replay-ul nu rulează căutarea. Schimbarea numelui unei reguli nu este automat schimbare de comportament. O versiune fără plan admis este semnalată separat, nu mascată ca implicație vacuă.

Domeniu: până la 32 variabile și 80 de reguli per versiune; constrângeri întregi de forma diferență ≤ limită. Nu optimează personalul, utilajele sau stocurile, nu interpretează documente legale și nu execută planul. Nu substituie un solver generic de optimizare.

### Verificare pe un reper public

[PSPLIB j30 — TUM](https://www.om-db.wi.tum.de/psplib/getdata.php?mode=sm), Kolisch și Sprecher. `benchmarks/psplib_j30.py` extrage doar predecesorii și duratele din 24 de instanțe J30. Verifică mai întâi lungimea căii critice atât prin calcul separat, cât și prin indicatorul MPM publicat. Pentru fiecare fișier a comparat un termen inițial cu două modificări introduse de test: termen strâns, dar fezabil și termen sub calea critică, imposibil. **48/48** clasificări la fel ca referința. Au fost ignorate resursele; nu sunt rezultate pentru problema completă RCPSP și nu reprezintă un test comercial. Fișierele originale PSPLIB nu sunt redistribuite; rezultatele derivate și scriptul sunt în `benchmarks/`. Timpul măsurat este doar execuția locală a motorului pe acest lot, nu timpul economisit unui client.

Reproducere, cu ZIP-ul oficial descărcat separat:

    python3 benchmarks/psplib_j30.py /cale/j30.zip

### Valoare și primul pilot

Cumpărătorul de încercare nu este „oricine folosește AI”. Este o echipă care schimbă frecvent reguli de precedență, termene și decalaje între etape într-un sistem de gestiune. Înainte de lansare, comparăm vechiul export cu noul export și livrăm un raport cu impactul și martorii concreți. Un exemplu înainte/după care poate fi arătat clientului este inclus. Pilotul trebuie să compare cu fluxul lor actual: câte schimbări sunt clarificate, cât timp ia verificarea și dacă există un caz real pe care îl prindem înainte de lansare. Produsul nu are încă adopție, clienți sau venit validat.

Detectarea conflictelor există deja în [CPLEX](https://www.ibm.com/docs/en/icos/22.1.2?topic=feasibility-issues-infeasibility-unboundedness) și există solvere mature precum [OR-Tools](https://developers.google.com/optimization/cp/cp_solver/). Diferența propusă este raportul bidirecțional gata de folosit, cu martori și replay, pentru acest format precis; nu un solver mai bun în general.

### Studio Unified — allocation extension
`python run.py verify allocation` computes minimum variable cost for a single integer demand, independent capacities and nonnegative constant unit costs in cents. `allocation-replay` checks feasibility and an exact dual lower bound, or insufficient total capacity. No fixed charges, multi-product coupling or real customer data are assumed. The Studio menu exposes both operations. 500 deterministic small instances are compared with exhaustive enumeration. External donor tests still require their original environments.

### Certified transportation
`python run.py verify transport` and `python run.py verify transport-replay`.
Supply and demand vectors, integer cents per unit, null for prohibited routes.
Flow order: source-to-supply edges, permitted routes in row-major order,
then demand-to-sink edges. Optimality is checked by flow conservation and
nonnegative reduced costs on every residual edge. Infeasibility uses a cut
of capacity below total demand. Budget exhaustion is UNRESOLVED. Standard
successive shortest augmenting paths, no novelty claim. Studio and local job
API expose the same solver. No fixed charges, time windows or vehicle routing.

### Multi-period production
`python run.py verify production` and `python run.py verify production-replay`.
The model reduces production and unlimited inventory to the existing certified transportation engine. Each arc from period i to j >= i has cost unit_cost[i] + sum(holding_cost[i:j]); no backorders, zero initial/final inventory, one product, at most 16 periods. Costs are integer cents. The verifier checks the transport dual/cut and reconstructs the displayed plan. No setup costs or storage capacity constraints. 500 seeded exhaustive differential cases.
