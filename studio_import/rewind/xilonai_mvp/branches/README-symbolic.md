# XILON Symbolic Shifts: reluare 0.2

Pentru XilonDev. Un experiment local de separare a muncii între procese și de verificare a reunificării. Nu a fost rulat pe mai multe mașini și nu pretinde accelerare măsurată.

## Cod refolosit nemodificat

Toate modulele sunt importate dintr-un checkout furnizat de utilizator, nu redistribuite în această arhivă:

- [xilon_checkpoint_core.py](https://github.com/Xilonalpha/xilonaimate/blob/2b858962d1d8e7cc79d70c61759481dd530dfeb2/xilon_sorted_rises/xilon_checkpoint_core.py): numai o frunză deschisă poate fi înlocuită.
- [proof_pool17.py](https://github.com/Xilonalpha/xilonaimate/blob/2b858962d1d8e7cc79d70c61759481dd530dfeb2/xilon_omitted_round17/proof_pool17.py): pachete comprimate cu deduplicare după conținut și verificare a amprentei fiecărui obiect.
- `linear.py` / `separation.py`: verifică imposibilitatea ramurilor și calculează exact transporturile binare.

## Flux și experiment

Parametrii întregi satisfac 0≤a≤b≤c, fără plafon superior. Suma este 3·2^a + 5·2^b + 9·2^c + 2^(b+2).
Frontiera înghețată are 13 sarcini. Două procese locale le-au rezolvat alternativ: 7 și 6. Am pus deoparte dovada cu 6 sarcini, am salvat o stare cu exact 6 ramuri încă deschise, apoi am reluat numai acele șase din starea salvată. Rezultatul final a fost identic cu unificarea dovezilor originale, inclusiv în ordine inversă. Setul complet de ponderi posibile este {2,3,4,5,6}; nu depinde de verificarea separată făcută pe intervalul finit 0–24. Verificarea integrală a celor 369 de noduri nu a cerut rerularea căutării.

Fiecare pachet este legat de frontiera exactă și fiecare ramură se verifică în contextul ei, derivat din traseu, înainte de înlocuire. Un certificat incomplet, o cale străină, o ramură dublată, o ramură încă deschisă sau un certificat de vid înlocuit cu un martor sunt refuzate. Un rezultat parțial poate fi salvat dar nu este o dovadă finală. Pachetele sunt scrise atomic la nivel de fișier. Nu există server, autentificare, semnături digitale, protecție pentru intrări ostile mari sau gestionare de lucrători de producție.

Reutilizarea pool-ului a comprimat două rădăcini cu același arbore dedesubt la 250 de obiecte distincte, a reconstruit exact ambele înregistrări și le-a reverificat. Schimbarea unui octet dintr-un obiect a fost detectată. Nu este un benchmark de compresie.

## Reproducere, Python 3.10+

    python3 resume.py --repo /cale/xilonaimate --spec experiment.json jobs frozen.json
    python3 resume.py --repo /cale/xilonaimate --spec experiment.json merge frozen.json nou.json worker-a.json worker-b.json
    python3 cells.py check /cale/xilonaimate experiment.json nou.json
    python3 pool_roundtrip.py /cale/xilonaimate experiment.json result.json

Pentru teste, pune directorul direct sub checkout (testul folosește repository în `..`) și rulează `python3 -m unittest -v`. Varianta `python3 -O -m unittest -q` trebuie să dea același rezultat. Pentru a salva doar progresul din worker-a, folosește comanda merge cu `worker-a.json --partial`, apoi `jobs` pe noul fișier, reemite sarcinile deschise și atașează rezultate noi legate de acel checkpoint. Fiecare lucrător poate folosi un checkout separat cu aceleași module; nu trebuie să împartă fișiere temporare.

## Unde merită testat

Recomand un modul local de verificare, întâi pe o sarcină de inginerie unde rulările se opresc sau se repetă scump. Măsurăm timpul până la reluare, timpul verificării față de recalculare și mărimea certificatelor. Fără acel reper nu aș construi o rețea sau un serviciu cu abonament. Fracționarea muncii cu dovezi reunite nu este în sine nouă; [Cube-and-Conquer](https://arxiv.org/abs/1605.00723) oferă un precedent în SAT. Aici dovedim transferul metodei XILON la un alt tip de calcul, nu prioritatea.
