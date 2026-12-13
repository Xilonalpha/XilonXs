# XILON: trei teste cu formule de paritate Tseitin

Pentru fiecare muchie există o variabilă booleană. Pentru fiecare vârf,
XOR-ul variabilelor muchiilor incidente trebuie să fie egal cu sarcina
vârfului. CNF-ul enumeră și interzice exact atribuțiile locale cu paritate
greșită. Un singur vârf cu sarcina 1 duce la contradicție: XOR-ul tuturor
ecuațiilor anulează fiecare muchie de două ori, deci obținem 0 = 1.
Formulele de control au sarcinile toate 0 și sunt satisfăcute de atribuirea
identic nulă. Verificatorul controlează și echivalența CNF–paritate pentru
fiecare atribuire completă.

| Graf | Variabile | Clauze | Lățimea minimă | Stări în certificatul inferior | Pași de rezoluție în trasă |
|---|---:|---:|---:|---:|---:|
| C4 | 4 | 8 | 2 | 33 | 7 |
| K4 | 6 | 16 | 4 | 361 | 31 |
| K3,3 | 9 | 24 | 5 | 4.555 | 71 |

Lățimea este maximul numărului de literali din orice clauză folosită,
inclusiv premisele folosite. Nu se includ tautologii. Dacă (W) este
lățimea raportată, certificatul superior este o refutare la lățimea (W),
iar certificatul inferior este o strategie pentru Duplicator în jocul
cu (W) jetoane. Jocul folosește premise de lățime cel mult (W-1).
Pentru C4, limita inferioară nu folosește nicio premisă, fiindcă toate au
lățime 2. Pentru K4 și K3,3 limitele inferioare depășesc lățimea premiselor.

## Reproducere

Rulează cu Node.js, fără dependențe externe:

```sh
node verify.cjs certificates.json
node generate.cjs regenerated.json
cmp certificates.json regenerated.json
```

Generatorul folosește saturație de rezoluție indexată prin literal și,
separat, un punct fix peste atribuiri parțiale. Verificatorul nu importă
generatorul. El controlează sintactic fiecare pas de rezoluție, iar pentru
certificatul inferior verifică: poziția goală există; nicio stare nu falsifică
o premisă admisă; fiecare restricție este permisă; la orice întrebare
admisă Duplicator are cel puțin un răspuns în set. Controalele negative
elimină poziția goală și, respectiv, schimbă ultimul pivot.

Acestea sunt trei etaloane finite pentru rezoluția propozițională.
Nu reprezintă o limită pentru toți algoritmii SAT, rezultate asimptotice
pentru familiile de grafuri sau o demonstrație a problemei P vs NP.

## Surse primare

- G. S. Tseitin, *On the Complexity of Derivation in Propositional Calculus*,
  https://doi.org/10.1007/978-3-642-81955-1_28
- E. Ben-Sasson și A. Wigderson, *Short Proofs Are Narrow*, definiția 4.1,
  https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf#page=7
- A. Atserias și V. Dalmau, *A Combinatorial Characterization of Resolution Width*, teorema 2,
  https://www.cs.upc.edu/~atserias/papers/width/ccc03.pdf#page=4
