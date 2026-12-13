XILON • lățimi exacte în rezoluție • șase instanțe de referință
============================================================

Instanță                 Variabile   Clauze   Lățime exactă
PHP(2 porumbei,1 loc)          2          3           2
PHP(3 porumbei,2 locuri)        6          9           2
PHP(4 porumbei,3 locuri)       12         22           3
Tseitin C4                      4          8           2
Tseitin K4                      6         16           4
Tseitin K3,3                    9         24           5

Fiecare lățime w este însoțită de o refutare validă de lățime w,
plus un certificat verificabil că lățimea w-1 nu este suficientă.
Pentru PHP avem o saturație comprimată și o verificare suplimentară
prin jocul atribuirilor parțiale. Pentru Tseitin, limita inferioară
este o strategie explicită de apărare în acel joc. Am testat și
controale satisfiabile, plus certificate mutate intenționat.

Exemplul K3,3 cu sarcină impară: certificatul superior are 95 de linii
(inclusiv axiomele utilizate), dintre care 71 sunt pași de rezoluție.
Certificatul inferior explicit conține 4.555 de stări de joc.

Reproducere, fără pachete externe:
  sha256sum -c SHA256SUMS.txt
  cd php && python3 verify_saved.py
  cd ../tseitin && node verify.cjs

Cazurile PHP numără clauzele-axiomă folosite la lățime. La lățime 2,
axiomele pozitive de lățime 3 ale PHP(4,3) nu pot fi utilizate.
Acestea sunt etaloane finite pentru rezoluție, nu o limită pentru
SAT în general și nu o demonstrație a problemei P vs NP.

Surse originale:
  Haken, The intractability of resolution:
  https://www.sciencedirect.com/science/article/pii/0304397585901446
  Tseitin, On the Complexity of Derivation in Propositional Calculus:
  https://doi.org/10.1007/978-3-642-81955-1_28
  Atserias–Dalmau, A Combinatorial Characterization of Resolution Width:
  https://www.cs.upc.edu/~atserias/papers/width/ccc03.pdf#page=4
