# XILONAI: Burnside, lotul q=4, n=5

Alături de manuscrisul de lucru sunt sursele analizei, trei
implementări de acoperire exactă, registrele JSONL, jurnalele,
scripturile de obținere a corolarelor Lean din sursele originale și
rezultatele de control. Sursele anterioare nu au fost modificate.

## Verificare

- Necesită Python 3, C++17 și GMP (gmpxx).
- Pentru reluare completă a loturilor delimitate, rulați
  `bash replay-counts.sh`. Rezultatele se scriu într-un subdirector
  nou, dacă păstrați registrele inițiale.
- Pentru verificarea rapidă a subtotalurilor și a tuturor termenilor
  4D între jurnalele independente, rulați `python3 check_strata.py`.
- Registrele nule înseamnă buget depășit, niciodată contribuție zero.
  `class-run2.jsonl` este Python cu memoizare și, unde a terminat,
  o verificare suplimentară Algorithm X. `class-run3.jsonl` și
  `class-run4.jsonl` folosesc un motor C++ separat cu bitseturi,
  memoizare și factorizarea componentelor. Când Python și C++ au
  returnat ambele o valoare, aceasta a fost comparată exact.
- Tabela completă 4D are 190 de termeni; Python și C++ concordă
  element cu element. Identitatea 4D a fost calculată și prin
  transfer cu măști, apoi comparată cu literatura.
- Nu pretindem că am terminat identitatea 5D sau toate clasele din
  stratul cu cinci direcții. Suma Burnside pentru cel mult patru
  direcții nu le include.
- Lean 4.33.1/Mathlib la revizia
  `0df444a360eaa60ab8c11dca51a86af692955474`, cu baza proiectului
  anterioară în LEAN_PATH. Compilați în ordine `DualSaturation`,
  `ProfileSaturation`, `TightLineGeometry`, apoi `IsolatedTight`
  și `PendentTight`. Jurnalele `#print axioms` ale teoremelor noi
  nu au `sorryAx` sau `native_decide`. Trecerea geometrică
  exhaustivă la toate completările este încă demonstrație de
  manuscris, nu o teoremă Lean integrală.

Manuscrisul separat este disponibil ca `Manuscript.md` și
`manuscript.tex` (sursă editabilă).

## Rezultate ale acestei runde

- 4D: 851 clase în total; 190/190 termeni concordă.
- 5D la s=6, exact patru direcții:
  3.251.630.825.488.724.381.146 clase pentru fiecare bază necanonică.
  Cel mult patru direcții: 3.258.137.923.217.011.399.131 clase.
- Registrul 5D cel mai avansat: 256/506 termeni închiși,
  250 neevaluați. Dintre cei 256, un total de 168 au fost
  reproduși de ambele motoare DP; pentru 76 a terminat și
  Algorithm X separat. Pentru stratul exact-cinci, contribuția
  parțială dă o bornă inferioară 1.019.357.309, nu o valoare
  exactă. Numai din termenii verificați de ambele DP, borna
  inferioară este 2.995.092.
- Verificare a registrului final cu
  `XILON_5D_LEDGER=class-run4.jsonl python3 check_strata.py`.
- Benchmark-ul transferului 4D a fost confirmat separat prin
  `identity4-dfs.cpp` și prin valoarea publicată de Schaefer.
