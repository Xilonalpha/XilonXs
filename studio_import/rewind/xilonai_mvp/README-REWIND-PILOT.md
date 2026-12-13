# XILON Rewind: un pilot pe două versiuni reale XilonXs

Acesta este un pilot de regresie reproductibil pentru **motorul de căutare de
dovezi matematice**, nu un benchmark comercial. Commiturile sunt
[`0a74dd2`](https://github.com/Xilonalpha/XilonXs/commit/0a74dd221a9f0efb49094cbcd017377879565b1a)
și [`50c83ab`](https://github.com/Xilonalpha/XilonXs/commit/50c83aba7e3a8cd277486797cd32c5f1d73dc9e2).
Programul verifică amprentele fișierelor și execută local codul original din ambele versiuni.

## Cum rulezi

Din directorul `xilonai_mvp`, cu Python, Git, Node.js 24 și istoricul local XilonXs:

```sh
export XILONXS_ROOT="$HOME/XilonXs"
python3 run.py studio
```

Deschide `http://127.0.0.1:8779`. Alege **Rewind · pilot pe XilonXs**, apoi apasă
**Rulează verificarea**. Exportul JSON reproduce rezultatele. Butonul **Verifică independent raportul**
reverifică partea matematică Rewind (modulul de acoperire), fără să pretindă că reexecută commiturile.
Dacă ai un clone superficial, ai nevoie de ambele commituri în istoricul local. Nu este necesară nicio cheie API.

Fără interfață, rulează `python3 -m unified.xs_budget_pilot > xs-budget-pilot.json`.
Pentru teste: `python3 -m unittest test_xs_budget_pilot -v`.

## Ce s-a măsurat

Fiecare formulă are n clauze unitare pozitive pe variabile diferite și apoi
clauza unitară opusă primei. Cazurile sunt construite din această regulă, nu provin
din traficul unui client. Bugetul minim de perechi pentru a obține refutarea:

| Clauze pozitive | Înainte | După |
| --- | ---: | ---: |
| 8 | 29 | 1 |
| 32 | 497 | 1 |
| 128 | 8.129 | 1 |

Pentru această familie și în ordinea testată, vechea versiune numără toate cele
n(n−1)/2 perechi de prefix și încă una care rezolvă contradicția. Noua versiune
indexează literele opuse și ajunge direct la perechea relevantă. Cele 28 de
execuții includ pragurile, vecinătățile lor și un control fără diferență.
În cazul controlului clauzele opuse sunt primele. Fiecare refutare este controlată
independent prin perechea de clauze unitare; pentru noua versiune trece și verificatorul de urme XilonXs.

Rewind a certificat că un singur **buget** (1 pereche) expune toate cele trei
schimbări din model. Rularea efectivă verifică separat fiecare formulă în ambele
versiuni. Nu am redus cele 28 de execuții de referință la una. `UNKNOWN` nu
înseamnă satisfiabil. Contoarele nu sunt măsurători de timp și nu permit
generalizarea la alte formule.

Pentru integritatea acestei versiuni folosește `sha256sum -c SHA256SUMS-pilot.txt`. Celelalte manifeste aparțin versiunilor istorice.
