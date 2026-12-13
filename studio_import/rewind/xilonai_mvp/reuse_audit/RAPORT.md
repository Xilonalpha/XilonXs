# XILONAI: ce se poate construi din xilonaimate

Audit de reutilizare pentru XilonDev. Ramura `main`, [instantaneul 2b85896](https://github.com/Xilonalpha/xilonaimate/tree/2b858962d1d8e7cc79d70c61759481dd530dfeb2). Nicio modificare în GitHub.

## Ce există în cod

Inventarul principal are 543 de fișiere sursă, nu 543 algoritmi. Am verificat conținutul față de identificatorii Git, am indexat funcțiile și clasele Python și am făcut inspecție statică pentru celelalte limbaje. TSV-ul păstrează o urmă pe fișier. Arhivele sunt inventariate separat; fișierele duplicate apar în locațiile lor și nu reprezintă metode distincte. Vezi `acoperire.txt` pentru acoperirea efectivă. Faptul că o sursă apare în inventar nu înseamnă că am rulat toate cercetările ei.

| Familie | Cod relevant | Ce poate face în alt produs | Ce nu transferăm automat |
|---|---|---|---|
| Aritmetică rară | [separation.py](https://github.com/Xilonalpha/xilonaimate/blob/2b858962d1d8e7cc79d70c61759481dd530dfeb2/xilon_fraction_state/separation.py), [carries.py](https://github.com/Xilonalpha/xilonaimate/blob/2b858962d1d8e7cc79d70c61759481dd530dfeb2/xilon_proof_engine/cumulative/carries.py) | Semnul exact al sumelor dyadice, numărul de biți unu la coeficienți nenegativi, limite inferioare de transport în ferestre disjuncte. | Scorul pe blocuri nu calculează popcount pentru coeficienți semnați; limitele de transport nu sunt, în general, numărul exact al transporturilor. |
| Constrângeri întregi și acoperire | [linear.py](https://github.com/Xilonalpha/xilonaimate/blob/2b858962d1d8e7cc79d70c61759481dd530dfeb2/xilon_proof_engine/linear.py), [check.py](https://github.com/Xilonalpha/xilonaimate/blob/2b858962d1d8e7cc79d70c61759481dd530dfeb2/xilon_proof_kernel/check.py) | Negarea unei reguli poate da un martor sau o dovadă de imposibilitate. Parcurgerea ambelor ramuri împiedică omiterea unei combinații de parametri. | Nu este un solver competitiv implicit și nu verifică arbitrar limbaje de programare sau hardware. |
| Grafuri și simetrii | `xilon_inventory_audit/verify.py`, `xilon_commute/`, `xilon_family_invariants/quotient.py`, `xilon_universal_families/factors.py` | Inventar de grafuri shift-add, refolosirea subexpresiilor, verificarea o singură dată a unei familii când simetria și toate condițiile sunt demonstrate. | Reducerile specifice lanțurilor crescătoare nu enumeră automat toate circuitele cu scăderi, trunchieri și mai multe ieșiri. |
| Reluare și proveniență | `xilon_proof_resume/resume.py`, `xilon_sorted_rises/xilon_checkpoint_core.py`, `xilon_history_audit/`, `xilon_exhaustivity_live/` | Căutări întreruptibile, registre de rezultate fără dublă numărare, separarea ramurilor verificate de cele încă deschise, verificare în CI. | Formatul certificatelor trebuie versionat. Replay-ul unui lot nu dovedește exhaustivitatea modelului de intrare. |
| Metode specializate | `xilon_omitted_round*/`, `xilon_active_*/`, `xilon_equality/`, `xilon_external_replay/` | Sursă de idei și teste pentru un export curat, nu componente de produs ca atare. | Registrul Knuth–Stolarsky, teoremele altor autori și căutările neterminate nu sunt funcții comerciale. |

## Direcțiile, în ordinea în care le-aș testa

**1. Verificator de optimizări pentru filtre digitale și aritmetică fixed-point.** Un inginer încarcă un filtru de referință și o variantă mai ieftină, cu mai puține operații sau biți intermediari. Pentru un domeniu suportat de intrări și parametri, XILON verifică identitatea sau că eroarea rămâne sub toleranță, și emite dovezi sau un exemplu exact unde se rupe. Numai pentru variantele validate comparăm costul. Punctul de plecare: un filtru FIR audio, fără saturație, cu semantica de rotunjire fixată explicit, înainte de a accepta cazuri mai largi. Modulul aritmetic pentru coeficienți și cel de certificate sunt deja utilizabile pe subprobleme. Pentru verificarea filtrului complet lipsește modelul pentru intrări, trunchieri, rotunjiri, overflow și eventual saturație; trebuie scris și verificat, nu dedus din popcount.

**De ce nu un alt generator shift-add:** [PAGSuite](https://github.com/kammoh/pagsuite) are optimizări euristice și exacte de adder graphs. [Garcia și colab.](https://arxiv.org/abs/2210.02742) au atât obiective de cost hardware, cât și flux de generare VHDL prin FloPoCo. [Yosys](https://yosyshq.readthedocs.io/projects/yosys/en/stable/cmd/index_passes_equiv.html) are deja verificare de echivalență. Ipoteza de diferențiere XILON: un certificat compact cu o limită **parametrică a erorii** pentru o clasă de rescrieri, fără expandarea tuturor biților sau tuturor parametrilor. Ipoteză, nu rezultat demonstrat. Primul test: comparație cu baseline-ul CSD/shift-add și Yosys pe fidelitate exactă; implementarea de referință cu aritmetică exactă pe cazurile de eroare. Raportează timp, memorie, mărimea certificatului și costul sintetizat, nu doar numărul de adunări. Dacă nu bate un reper măsurabil sau nu acoperă o garanție cerută de ingineri, nu construim produsul.

**2. Biblioteca de aritmetică rară și analiză pe intervale de exponenți.** Poate fi extrasă mai repede, cu semn, egalitate și pondere pentru domeniile suportate. Are sens ca nucleu/API, dar nu avem încă un cumpărător cu o problemă suficient de dureroasă. Aritmetica comprimată nu este nouă: [Myasnikov, Ushakov și Won](https://arxiv.org/abs/1006.2570) studiază deja comparații și operații pe reprezentări comprimate.

**3. Serviciu de certificate pentru optimizare.** Verificare și reluare portabilă în CI pentru o clasă precisă. Pentru probleme întregi generale, [SCIP/VIPR](https://github.com/scipopt/vipr) reprezintă deja un reper. Nu recomand un competitor generalist. Certificarea ar merita ca parte a produsului 1.

## Ce am rulat

- 28 de teste din suită: separare pe blocuri, nucleu, motor, ferestre, familii.
- Adaptarea `probe.py` importă două module originale. Compară 20.000 de rezultate cu aritmetica directă pe intrări scurte și verifică două expresii cu un decalaj de 10^12 poziții binare fără alocarea acelui număr dens.
- Verifică separat un exemplu cu și fără soluție întreagă la un termen de ordinul 10^80. Nu este un benchmark hardware sau o demonstrație a superiorității comerciale.

Comandă din orice director: `python3 probe.py /cale/către/xilonaimate`. Raportul și scriptul nu redistribuie codul original. Înainte de distribuirea unui produs trebuie verificate licențele, autorii și proveniența fișierelor preluate.
