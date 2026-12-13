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
