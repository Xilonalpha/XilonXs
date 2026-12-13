# Completitudinea semnăturii structurale XILONAI

## Familii de bază: teoremă Lean

Pentru s fix, s≥6, în forma Type C cu s blocuri
disjuncte și două centre, ambele configurații având o acoperire
de cost cel mult U₂(s), teorema
`signature_eq_iff_basePaletteIso_at_threshold` demonstrează:

    aceeași incidenceSignature ↔ izomorfismul familiei de bază.

Izomorfismul înseamnă o bijecție pe culorile folosite, o bijecție
pe blocuri și opțional schimbarea celor două centre. El păstrează
apartenența la fiecare listă, nu doar adiacențele în graful de
intersecție. Pentru cele trei forme, centrele sunt intrinseci
(au grad ≥ s−1, iar orice bloc are grad ≤2); deci nicio bijecție a
familiilor de liste nu ar putea confunda un centru cu un bloc.
Acest ultim argument despre grade este explicat aici separat.

Demonstrația aliniază rândurile de incidență prin potrivirea
blocului excepțional, dacă există. În fiecare bloc construiește
bijecții între cele trei mulțimi de culori: din A, din D și neutre.
Adaugă bijecțiile pentru culorile exterioare și le lipește într-o
bijecție pe întreaga paletă. Reciproc, o bijecție care păstrează
listele păstrează intersecțiile, cardinalitățile și semnătura.

Partea structurală, odată date profilurile, nu are dependențe
native. Teorema la prag moștenește aceleași 42 ale bazei de
verificare folosite. Nu este numărul auditului global Audit33.
Sunt module adăugate, fără modificarea teoremelor existente.

## Completări: contraexemple și invarianți mai fini

### Familia canonică, toate s≥6

Conform Teoremei 3.2 din Paper I, într-un martor cu ambii marcatori
în blocul j, alegem o direcție e(j)≠j și acoperim produsul neutru
prin toate liniile paralele pe acea direcție. Facem alegerea
independent pentru fiecare j. O izomorfie induce o permutare π
a blocurilor. Un membru neforțat își identifică unic blocul dublat
j și blocul omis e(j), așadar trebuie să satisfacă π∘e=g∘π.
Reciproc, orice asemenea π se ridică la o redenumire de culori
care duce o completare paralelă în cealaltă.

Prin urmare, izomorfismul grafului funcțional al lui e este un
invariant complet pentru completările paralele canonice.
Un ciclu de lungime s și reuniunea ciclurilor de lungimi 2 și s−2
au aceeași semnătură (0,0) și același număr de omisiuni pentru
fiecare bloc. Nu sunt conjugate: doar al doilea are un 2-ciclu.
Controlul Lean separat verifică neconjugarea la s=6.

Pentru completările canonice neparalele, reprezentarea completă
dată de Teorema 3.2 este familia partițiilor de linii indexate
după blocul dublat. Se ia orbita sub permutarea simultană a
blocurilor și redenumirile independente ale paletelor neutre
(aceeași redenumire într-un bloc oriunde apare). Schimbul global
al centrelor nu schimbă partițiile. Matricea M[j,i] a numărului
de linii cu bloc dublat j și direcție i, până la permutarea
simultană a rândurilor și coloanelor, e un filtru mai fin decât
multisetul sumelor coloanelor, nu un invariant pretins complet.

Sursă: Paper I, Teorema 3.2, Propoziția 3.5 și figura 4:
https://arxiv.org/html/2612.00371v1#S3

### Cele două familii cu bloc excepțional

Se pot construi explicit completări optime neizomorfe și aici.
Păstrăm părțile forțate, normale și dublate din construcțiile
`e1RightFamily` și `e2RightFamily`. Partea specială constă
dintr-o pereche intrinsecă de marcatori și reprezentanți neutri
din blocurile obișnuite, omițând unul dintre acestea. Perechea
este (culoarea exterioară, marcatorul centrului D din blocul
pendent), respectiv (cele două culori exterioare) în cazul izolat.

Martorii speciali sunt punctele produsului neutru cu s−1
coordonate, fiecare de mărime q=s−2 (în cazul izolat, culoarea
din blocul izolat se poate alege independent și apoi se elimină).
Orice partiție în linii de coordonate înlocuiește partea specială:
fiecare linie dă un membru cu cei doi marcatori și coordonatele
fixate. Toate punctele rămân acoperite, numărul de membri este
q^(s−2), iar restul claselor de martori rămân acoperite de părțile
neschimbate. Optimalitatea rămâne U₂(s), prin limita inferioară.
Niciuna dintre celelalte părți nu conține simultan acești doi
marcatori, deci partea înlocuită se recunoaște din completare.

În acest subansamblu, invariant complet: orbita partiției sub
permutarea blocurilor obișnuite și sub redenumirile independente
ale paletelor lor. Necesitatea vine din recunoașterea perechii
de marcatori și a blocului excepțional, iar suficiența din
faptul că aceste redenumiri păstrează părțile neschimbate.
Un cod canonic exact (nu neapărat rapid) sortează codurile liniilor
și ia minimul lexicografic sub toate redenumirile permise.

Nici histograma direcțiilor nu e completă: alegem două direcții
f,g, fixăm toate celelalte coordonate pentru a obține felii
bidimensionale, iar în exact două felii folosim linii pe f, în
toate celelalte pe g. Într-un exemplu cele două etichete de felie
sunt la distanță Hamming 1, în celălalt la 2. Histogramele sunt
identice, dar permutările de coordonate și de simboluri păstrează
distanța. Am verificat exact la s=6 toate cele șase construcții
(două pentru fiecare bază): 21.038 liste în fiecare completare,
cu acoperirea tuturor martorilor minimali din descrierea structurală.
Demonstrația pentru s arbitrar de aici este combinatorică, separată
de controlul Python și formalizarea Lean a bazelor.

Nu revendicăm în acest pachet o formalizare Lean exhaustivă a
tuturor completărilor cu bloc excepțional sau prioritate universală.

## Argumentul de exhaustivitate pentru completări pentru formele necanonice

Argument separat de Lean, folosind distribuțiile din dualele
`PendentCapacity.lean` și `E2Dual.lean`. Notăm p=s−1 și q=s−2.
În cazul pendent, greutățile pozitive sunt: 1 pe transversalele
forțate, 1/p pe martorii dublați și normali, 1/q pe martorii
speciali. Martorii normali folosesc culoarea exterioară a, nu
folosesc marcatorul d₀ din blocul pendent i, și au un marcator D
într-un bloc obișnuit. Martorii speciali folosesc a,d₀ și culori
neutre în toate blocurile obișnuite. Ceilalți martori cu a,d₀
și cel puțin un marcator D obișnuit au greutate zero. În cazul
izolat, greutățile sunt 1 pe transversalele forțate, 1/s pe
martorii dublați și pe cei cu o culoare exterioară, 1/(sq)
pe cei cu ambele exterioare.

Pentru orice completare optimă, se însumează incidențele între
membrii ei și martorii minimali, cu aceste greutăți. Constrângerile
duale dau încărcare ≤1 pentru fiecare membru. Cum greutatea totală
este U₂(s), iar completarea are U₂(s) membri, fiecare membru are
încărcare exact 1 și orice martor cu greutate pozitivă este
acoperit exact o dată. Acesta este criteriul de exhaustivitate.

**Membri fără culori exterioare.** Dacă ating toate blocurile,
sunt transversale. Când ating ambele centre sunt forțați. Dacă
ating un singur centru, au cel mult două extensii minimale:
una adaugă unica exterioră a celuilalt centru, iar cealaltă
adaugă un marcator în blocul în care reprezentantul curent este
unicul marcator al centrului deja atins. Alt marcator de adăugat
într-un bloc ar face redundant reprezentantul curent. Orice
extensie astfel numărată are greutate cel mult 1/q, iar 2/q<1.
Dacă transversalul nu atinge niciun centru, doar unica pereche
de culori exterioare îl poate extinde minimal, dacă ea există,
tot cu încărcare subunitară. Dacă membrul omite un bloc, numai
martorii dublați îl pot conține. El omite atunci un singur bloc,
iar încărcarea este numărul reprezentanților neutri ai blocului
omis împărțit la p (pendent) sau s (izolat). Numai blocul
excepțional i poate da egalitate. Astfel toți membrii dublați
construiți prin omiterea lui i sunt forțați.

**Cazul izolat.** Un membru cu o culoare exterioară omite un
bloc. Dacă atinge al doilea centru, martorii care îl conțin
restaurează în blocul omis un reprezentant care evită centrul
deja reprezentat de culoarea exterioară. Încărcarea 1 cere
s astfel de alegeri, ceea ce obligă omiterea lui i. Dacă
membrul nu atinge al doilea centru, are cel mult o extensie
cu un singur exterior (un marcator al celui de-al doilea
centru) și cel mult s extensii cu două exterioare (o culoare
neutră în blocul omis). Încărcarea este cel mult 1/s+1/q<1.
Un membru cu ambele exterioare omite două blocuri. Condiția
de încărcare 1 cere sq perechi de reprezentanți neutri,
deci omite i și un bloc obișnuit. Unicitatea acoperirii cere
exact o partiție în linii a produsului neutru obișnuit.

**Cazul pendent.** Un membru cu a și d₀ poate avea încărcare 1
numai ca linie specială; celelalte extensii au greutate zero.
Un membru cu a, fără d₀, este saturat numai ca linie normală:
omiterea unui bloc lasă p alegeri permise în blocul respectiv,
iar partea fixă trebuie să conțină deja un marcator D obișnuit.
În absența acestuia, există cel mult o extensie normală, sau
numai o extensie specială dacă blocul omis este i. Nicio sumă
de acest tip nu dă 1. Liniile normale saturate partiționează
martorii normali.

Presupunem că una dintre liniile normale variază un bloc
obișnuit j. Partea fixă are deja un marcator D într-un alt
bloc. Alegând marcatorul D la j, obținem un punct cu doi
asemenea marcatori. Înlocuim alegerea din i cu d₀: obținem
un martor zero care trebuie totuși acoperit. Un membru
special nu-l poate acoperi, deoarece eliminarea unei singure
culori nu îndepărtează ambii marcatori obișnuiți. Eliminarea
lui a dă un membru interior subunitar (transversal ce ratează
A). Rămâne doar eliminarea lui d₀: aceasta impune linia
normală în direcția i. Dar linia impusă intersectează în
punctul inițial linia normală aleasă în direcția j, dând
dublă acoperire a unui martor pozitiv. Contradicție.
Deci toate liniile normale sunt forțate în direcția i. Ele
acoperă și martorii de greutate zero. Libertatea rămasă este
exact partiția în linii a produsului special.

Rezultă, în ambele forme, descrierea prin orbite ale partițiilor
neutre de linii sub permutarea celor s−1 blocuri obișnuite și
redenumirile independente în cele s−1 palete de q culori.
Acest argument exhaustiv este în text, nu certificat integral
printr-o nouă teoremă Lean.

## Reproducere

În mediul Lean 4.33.1/Mathlib 0df444a360eaa60ab8c11dca51a86af692955474
cu fișierele .olean din baza lotului de verificare 42, în directorul
acestor surse rulați `bash replay-extension.sh /cale/absoluta/spre/baza`.
`python3 check-axioms.py` verifică jurnalele incluse;
`python3 check-completions.py` repetă controlul exact de dimensiune 6.
Nu pretindem o recompilare curată a tuturor modulelor de bază.
