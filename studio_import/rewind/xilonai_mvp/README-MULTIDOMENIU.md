# XILONAI Studio · multidomeniu
O singură aplicație locală care traduce trei tipuri de probleme într-un model cu numere întregi. Niciun cont, server la distanță sau model AI necesar pentru aceste trei funcții.

## Pornește
```sh
cd xilonai_mvp
python3 run.py studio
```
Deschide http://127.0.0.1:8779 în browserul de pe același dispozitiv. În Termux, pornește Studio în terminal și deschide adresa în browserul telefonului. Acceptă un exemplu, editează datele sau încarcă un fișier JSON local. Nu expune serviciul în rețea.

| Mod | Date | Obiectiv demonstrat | Exemplu |
| --- | --- | --- | --- |
| QA și acoperire | Cerințe și opțiuni cu costuri | Toate cerințele acoperite, cost minim; apoi cât mai puține opțiuni | Exemplu sintetic: 6 cerințe, 3 opțiuni, cost 12 |
| Logistică și alocare | Resurse, comenzi, matrice de costuri | Fiecare comandă o singură dată; cel mult o comandă pe resursă; cost minim | Matricea 5×4 din [Google OR-Tools](https://developers.google.com/optimization/assignment/assignment_example), cost 265; etichetele de logistică sunt adaptate |
| Achiziții și buget | Cost și puncte pentru fiecare opțiune, buget | Cel mai mare scor realizabil; la egalitate, cost minim | Exemplu sintetic: 131 de puncte la cost 930 din 950 |

Costurile și punctele sunt **întregi**, în unitățile tale; nu sunt estimări produse de aplicație. În alocare, `null` interzice perechea. Acoperirea permite suprapuneri. Selecția sub buget permite alegerea a zero opțiuni și alegerea fiecărei opțiuni cel mult o dată. Acesta nu este rutare de vehicule, rotație de ture, prognoză de stoc sau consultanță financiară. Exemplele nu sunt implementări la clienți.

## Ce verifică dovada
1. Un adaptor din `unified/domains.py` traduce datele în modelul original `optimize.py` și `solver.py`.
2. Martorul verifică toate restricțiile. Pentru fiecare obiectiv, o dovadă de acoperire a căutării exclude un rezultat strict mai bun; criteriile anterioare sunt fixate la optim.
3. Butonul **Verifică independent raportul** (sau încărcarea raportului în modul **Verifică dovada unui optim**) recalculează modelul din date, verifică amprenta și verifică martorul și dovada fără a chema motorul de căutare. Este un verificator Python separat de căutare, nu o demonstrație formalizată în Lean.
4. Numai datele și obiectivele modelate sunt certificate. `UNRESOLVED` înseamnă că nu s-a putut emite o dovadă, nu că nu există soluție. Limite prototip: 24 variabile binare, 20.000 de noduri per rulare, 450 kB pentru datele de replay.

Prin CLI: `python3 run.py verify domain-cover`, `domain-assign`, `domain-budget`, `domain-replay`. Treci o cale de intrare după numele modului pentru date proprii. Pentru replay prin CLI, salvează obiectul `evidence.replay_input` ca fișier separat.

## Proveniență și testare
Baza este XILONAI_MVP_0.2_Studio_Allocation.zip. Păstrează motoarele de cercetare, regula de comparare, adaptoarele XilonXs și opțiunile Lean din copia anterioară. Noile domenii reutilizează optimizarea întreagă și verificarea certificatelor din Studio; nu reutilizează în mod artificial teorema lui Clift sau teorema Allagan. Niciun depozit GitHub nu a fost actualizat.
`python3 -m unittest -v test_domains` testează exemplele, compară 120 de instanțe mici cu un calcul exhaustiv separat și încearcă modificări ale certificatelor. Jurnalele rulării sunt în `evidence-multidomain/`. Motoarele opționale cer indicatorii locali descriși în README.
