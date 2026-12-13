# XILON Rewind în același Studio

Compară două versiuni de reguli și generează **cel mai mic număr de cazuri de test care arată, cel puțin o dată, fiecare efect de regulă detectabil**. Raportul include intrări concrete, așteptarea înainte/după și dovada verificabilă separat. Dacă modelul sau dovada depășesc limitele, nu declară un optim.

## Încearcă
```sh
cd xilonai_mvp
python3 run.py studio
```
Deschide http://127.0.0.1:8779 pe același dispozitiv. În Rewind, încarcă exemplul, editează cele două tabele CSV și rulează. Exemplul este sintetic: patru reguli noi detectabile; două cazuri suficiente și necesare. Unul dintre cazuri arată trei efecte. Salvează raportul, apoi apasă **Verifică independent raportul** sau redeschide raportul exportat în modul **Verifică dovada lotului minim**.

Pentru scripturi: `python3 run.py verify rewind input.json`. Fișierul conține `before_csv` și `after_csv`; CSV-ul folosește antetul `rule,lhs,rhs,max_gap` și fiecare rând înseamnă `lhs − rhs ≤ max_gap`. Pentru verificarea din CLI, salvează obiectul `evidence.replay_input` ca JSON și rulează `python3 run.py verify rewind-replay dovada.json`.

## Ce garantează, exact
- Un efect este o regulă din versiunea țintă care poate fi încălcată de o intrare admisă de versiunea sursă. Sunt examinate ambele sensuri. Un efect nu este o estimare despre frecvența reală și nici o clasă de echivalență a tuturor comportamentelor anormale.
- Calculele sunt exacte pe numere întregi. O încălcare se exprimă ca inegalitatea inversă cu pragul deplasat cu o unitate. Se verifică toate grupările de efecte; fiecare grupare are un martor sau o contradicție reproductibilă.
- Acoperirea minimă se calculează separat pentru fiecare sens. Un test nu poate fi admis înainte și refuzat după în același timp cu a fi refuzat înainte și admis după. Într-un sens, orice acoperire poate deveni o partiție: aloci fiecare regulă unui singur test care o încalcă, iar eliminarea efectelor duplicate nu strică martorul. Recalcularea acestei valori folosește doar certificatele verificate, nu relansează căutarea de martori.
- În plus, cu `XILONXS_ROOT` către o copie locală compatibilă a XilonXs și Node care citește TypeScript, Studio verifică prin CDCL și replay RUP că un număr mai mic de teste nu poate acoperi efectele, dacă minimul pe sens e cel puțin doi. Se verifică amprenta fișierului XilonXs din [commitul fixat](https://github.com/Xilonalpha/XilonXs/blob/50c83aba7e3a8cd277486797cd32c5f1d73dc9e2/src/engine/cdclSolver.ts). Acest control suplimentar nu validează adaptorul CSV în sine. Nu e necesar pentru replay-ul local standard și nu este o formalizare Lean.
- Limite: 32 variabile, 80 rânduri pe versiune, 8 efecte detectabile pe sens, 450 kB pentru datele de replay. Toate cazurile de test trebuie interpretate de sistemul utilizatorului; Rewind nu execută efectiv teste în magazin sau pe alte sisteme.

Motorul reutilizează `rule_diff.py` și `schedule.py` pentru martori și contradicții. Testele compară 90 perechi de reguli cu un oracol exhaustiv separat pe un domeniu finit. Nu s-au modificat depozitele GitHub.
