# XILON FIR Pilot 0.1

Experiment de reutilizare pentru XilonDev. Nu modifică xilonaimate și nu include o copie a surselor sale.

Modele: 12 filtre FIR sintetice, de 15/31/63 de coeficienți, proiectate la 48 kHz cu [SciPy firwin](https://docs.scipy.org/doc/scipy/reference/generated/scipy.signal.firwin.html). Referința exactă este fișierul Q30 înghețat, cu gain DC unitar, nu funcția ideală sau rezultatul în virgulă mobilă. Fereastra de intrare poate conține orice eșantioane PCM semnate de 16 biți, independent. Obiectivul este eroarea punctuală maximă înainte de rotunjirea ieșirii, nu răspunsul în frecvență.

- `design.py` / `verify.py`: prima metodă. Programare dinamică pentru fiecare grup simetric, între rotunjire în jos și în sus. A ratat o soluție la 14 biți pentru filtrul de 15 coeficienți / 10 kHz.
- `global_design.py` / `verify_global.py`: metoda corectată. Explorează implicit toți coeficienții întregi simetrici cu gain DC unitar, la fiecare precizie. Verificatorul nu importă generatorul.
- `replay_xilon.py`: a doua verificare pentru limitele erorii, prin nucleul original [linear.py](https://github.com/Xilonalpha/xilonaimate/blob/2b858962d1d8e7cc79d70c61759481dd530dfeb2/xilon_proof_engine/linear.py). Din domeniul intrărilor și negarea limitei se construiește o contradicție în aritmetică întreagă. Nu verifică optimalitatea, care rămâne sarcina verificatorului independent.
- `compare.py`: reperul este rotunjirea la cel mai apropiat coeficient, urmată de corectarea coeficientului central pentru gain DC unitar. Nu este comparație cu un optimizator industrial.

## De ce este optim exact

Dacă referința h are numitor Q = 2^30, iar coeficienții noi k au numitor 2^b, diferențele întregi d = 2^(30-b)k − h însumează zero. Pentru intrări în [L,U], extrema pozitivă exactă este (U−L) ori suma diferențelor pozitive, împărțită la Q; extrema negativă este opusul. Alegerea individuală a lui L sau U realizează extrema. Deci minimizarea erorii echivalează cu minimizarea sumei valorilor absolute ale diferențelor întregi.

Perechile de coeficienți au multiplicitate 2, deci coeficientul central este par dacă gain-ul este unitar și b≥1. După înjumătățirea lui, toate variabilele contribuie la o singură sumă fixă. Costul este o sumă de funcții convexe absolute pe întregi, cu aceeași scară. Fiecare certificat prezintă un vector fezabil plus o pantă comună t. Pentru fiecare funcție, secanta din stânga este cel mult t, iar cea din dreapta este cel puțin t. Convexitatea garantează inegalitatea pentru orice alt întreg. La însumare, termenii cu t se anulează datorită sumei fixe. Acesta e certificatul de optimalitate, fără enumerare.

## Ce verificăm și ce nu

132 optime confirmate, 264 limite direcționale acceptate de nucleul XILON și 264 limite modificate cu o unitate în numărător, respinse. 75 de probleme mici comparate cu enumerare independentă. La pragul de 8 unități PCM, două cazuri cer cu un bit fracționar mai puțin decât reperul simplu. Cazul 31 / 10 kHz la 15 biți are eroare maximă 7,37757, față de 9,29649 pentru reperul de 15 biți. S-au verificat limitele acumulatorului întreg exact. Presupunem că implementarea păstrează precizia până la final; nu am verificat un circuit RTL, cuantizarea intermediară, puterea, suprafața, sau cerințe de bandă. Dacă ambele ieșiri sunt rotunjite la cel mai apropiat întreg, fiecare primește cel mult 0,5 unități de eroare; când eroarea dinainte de rotunjire e strict sub 8, diferența ieșirilor întregi e sub 9, deci cel mult 8. Aceasta este o limită sigură, nu o afirmație de optimalitate după rotunjire.

## Reproducere

Python 3.10+ fără pachete pentru generatoarele de certificate și verificare. SciPy 1.17.0 este necesar numai pentru a recrea fișierul de referință; pentru verificare utilizați fixture-ul livrat.

    python3 -m unittest -v
    python3 verify_global.py
    python3 compare.py
    python3 replay_xilon.py /cale/către/xilonaimate

Următorul experiment care poate schimba verdictul comercial: adăugăm un cost de implementare măsurabil și verificarea deplasărilor/rotunjirilor generate în RTL, apoi comparăm cu instrumente existente. Verificarea erorilor de precizie este un domeniu matur (de exemplu [Daisy](https://link.springer.com/chapter/10.1007/978-3-319-89960-2_15) și [fluxul FIR MathWorks](https://www.mathworks.com/help/dsp/ug/optimized-fixed-point-fir-filters.html)). Acest pilot dovedește transferul, nu prioritatea sau superioritatea.
