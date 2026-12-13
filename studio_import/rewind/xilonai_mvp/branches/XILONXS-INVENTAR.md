# XilonXs → XILONAI MVP 0.2 Studio

Instantaneu sursă verificat: [50c83ab](https://github.com/Xilonalpha/XilonXs/tree/50c83aba7e3a8cd277486797cd32c5f1d73dc9e2). Studio face apel local la copia ta XilonXs. Nu redistribuie codul upstream și nu modifică GitHub.

## Conectate în acest lot

1. **Căutare certificată prin rezoluție** (`certifiedResolutionEngine` + `exactResolutionWidth` + verificatoarele de trasă și de limită inferioară). Găsește o refutare și demonstrează lățimea minimă când bugetul permite. Lățimea este numărul maxim de literali dintr-o clauză folosită de dovadă, inclusiv axiomele folosite. Exemplul livrat are minimum exact **2**. Când limita de căutare este 1 pentru aceeași formulă, răspunsul corect este o limită inferioară, nu SAT. Nu este înlocuitor de solver industrial și nu spune nimic de unul singur despre P vs NP. Relația dintre lățimea și mărimea dovezilor e cunoscută; vezi [Ben-Sasson și Wigderson](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf).
2. **Verificator de lanțuri de adunare** (`trustedVerifyAdditionChainBigInt`). Verifică dacă fiecare termen este suma a doi termeni anteriori, împreună cu identitatea de transport binar (scăderea ponderii la adunare). Studio verifică independent apartenența la lanț și recalculează lungimea, pașii mici și ponderea. Exemplul trece de precizia întreagă JavaScript Number: ultimul termen este 2^64+1, 65 de pași, un pas mic, pondere 2. Nu afirmă că lanțul e optim sau că o conjectură e demonstrată.

Noile motoare apar în aceeași interfață, în grupul XilonXs. Pot rula și din terminal:

    export XILONXS_ROOT=/cale/catre/XilonXs
    python3 run.py verify resolution-width
    python3 run.py verify addition-chain

Node 24. Modulele sunt citite din checkout și verificate individual prin hash Git; în copia temporară se adaptează doar extensiile importurilor locale pentru Node. Modulul de rezoluție acceptă ca pilot clase de cel mult 180 de intrări și lățime maximă 6, cu buget explicit; oprirea sau depășirea timpului nu sunt verdict.

## Următoarele module, în ordinea propusă

- **Verificarea certificatelor DRAT/LRAT** (`dratLratEngine`): să verificăm certificate exportate de solvere existente. Încep cu fișiere LRAT publice și confrunt rezultatele cu un verificator separat. [CaDiCaL](https://drops.dagstuhl.de/storage/00lipics/lipics-vol377-sat2026/html/LIPIcs.SAT.2026.40/LIPIcs.SAT.2026.40.html) este un reper, nu o tehnologie ce trebuie rescrisă.
- **Verificarea algebrică** (`pcProofVerifier`): poate verifica trasarea Polynomial Calculus peste F₂ sau Q. Aș conecta verificatorul înaintea generatorului și aș folosi aceleași intrări CNF, pentru a putea compara certificate distincte ale aceleiași afirmații.
- **SAT incremental cu checkpoint** (`incrementalProver`): candidații sunt verificați și unele ramuri pot fi reluate. Are persistență proprie, deci îl adaptez la contractul Studio pentru stări deschise și identificarea intrării, nu adaug o a doua aplicație.
- **Rescrieri simbolice** (`symbolicRewriteAndEGraph`): e-graph, recurențe și baze Gröbner. Fluxul corect e «propune o identitate, apoi o validează separat în domeniul exact». Nu importăm toate regulile simbolice înainte de a testa domeniile și condițiile de validitate.

Nu includem aceste patru linii în inventarul modulelor executate în această livrare. Verificarea originală de trase pe rezoluție și clasificarea epistemică, adăugate anterior, rămân intacte.
