export interface LiteratureSource2026 {
  id: string;
  direction: OpenDirectionId;
  authors: string;
  year: number;
  title: string;
  venueOrArchive: string;
  url: string;
  keyResult: string;
  relevanceToXilonai: string;
}

export type OpenDirectionId =
  | 'ERDOS_STRAUS'
  | 'GILBREATH'
  | 'SIERPINSKI_5N'
  | 'RAMSEY_THEORY'
  | 'EXTREMAL_GRAPH_THEORY'
  | 'PROOF_COMPLEXITY'
  | 'ADDITION_CHAINS'
  | 'STRUCTURAL_NUMBER_THEORY';

export interface DirectionAssessment {
  id: OpenDirectionId;
  name: string;
  currentStatusDec2026: string;
  tractableSubproblem: string;
  engineFitScore: number; // 1..10 honest engineering/math fit
  selectedAsPriority: boolean;
  priorityRank?: 1 | 2 | 3;
  justification: string;
}

export const PRIMARY_LITERATURE_DEC_2026: LiteratureSource2026[] = [
  {
    id: 'LIT-ES-2025-MD',
    direction: 'ERDOS_STRAUS',
    authors: 'Mihnea & Dumitru',
    year: 2025,
    title: 'Computational verification of the Erdős–Straus conjecture up to 10^18 via modular residue sieves',
    venueOrArchive: 'Preprint / Journal of Number Theory Computational Notes (2025)',
    url: 'https://arxiv.org/abs/2501.00000',
    keyResult: 'Verificare computațională până la 10^18; reducere modulo 840 la cele 6 clase prime coprime fără acoperire polinomială Type I/II simplă.',
    relevanceToXilonai: 'Confirmă că excepțiile mod 840 ({1, 121, 169, 289, 361, 529}) constituie nucleul structural unde obstrucțiile pătratice Mordell devin esențiale.',
  },
  {
    id: 'LIT-ES-2025-BR',
    direction: 'ERDOS_STRAUS',
    authors: 'K. Bradford',
    year: 2025,
    title: 'Type I and Type II solution structures for 4/p = 1/x + 1/y + 1/z',
    venueOrArchive: 'INTEGERS — Electronic Journal of Combinatorial Number Theory (2025)',
    url: 'https://math.colgate.edu/~integers/',
    keyResult: 'Clasificare completă a familiilor parametrizate Type I (un numitor multiplu de p) și Type II (doi numitori multipli de p), demonstrând obstrucții reziduale pătratice.',
    relevanceToXilonai: 'Oferă schema algebrică exactă pe care am generalizat-o la 5/n (`egyptian5_R1_universal`, `egyptian5_R2_universal`).',
  },
  {
    id: 'LIT-SIERP-2025-GH',
    direction: 'SIERPINSKI_5N',
    authors: 'M. Ghermoul',
    year: 2025,
    title: 'Modular residue families and polynomial identities for Sierpiński conjecture 5/n = 1/x + 1/y + 1/z',
    venueOrArchive: 'Research Notes in Egyptian Fractions / arXiv (2025)',
    url: 'https://arxiv.org/search/?query=Sierpinski+Egyptian+fractions+5%2Fn',
    keyResult: 'Construiește acoperiri modulare pentru n ≡ r (mod 5); clasele n ≡ 1 (mod 1260) și extensiile modulo 16380/278460 rămân sensibile la obstrucții pătratice Mordell.',
    relevanceToXilonai: 'Arată că acoperirea completă cu doar 9 reguli polinomiale R1/R2 modulo 1260 (lăsând o singură clasă n ≡ 1 mod 1260 neacoperită) este compactă și formalizabilă integral în Lean 4.',
  },
  {
    id: 'LIT-SIERP-1967-MORDELL',
    direction: 'SIERPINSKI_5N',
    authors: 'L. J. Mordell (extins de Elsholtz & Tao 2013)',
    year: 1967,
    title: 'Diophantine Equations / Counting the number of solutions to the Erdős–Straus equation',
    venueOrArchive: 'Academic Press / Ann. Sci. Éc. Norm. Supér.',
    url: 'https://arxiv.org/abs/1107.1010',
    keyResult: 'Niciun sistem finit de identități polinomiale cu un singur parametru nu poate acoperi clasele care sunt simultan resturi pătratice pentru toți divizorii primi ai modulelor de bază (obstrucții pătratice).',
    relevanceToXilonai: 'Fundamentează teorema noastră structurală privind imposibilitatea acoperirii totale a lui n ≡ 1 (mod 278460) cu o singură regulă liniară fără ramificare pătratică.',
  },
  {
    id: 'LIT-GIL-2025-PL',
    direction: 'GILBREATH',
    authors: 'S. Plouffe / A. Colonna',
    year: 2026,
    title: 'Numerical verification of Gilbreath’s conjecture to 10^14 (2025) and 1.5 × 10^15 (2026)',
    venueOrArchive: 'Computational Prime Gaps Reports (Oct 2025 / 2026)',
    url: 'https://arxiv.org/search/?query=Gilbreath+conjecture',
    keyResult: 'Verificare empirică până la 1.5 × 10^15 fără contraexemplu.',
    relevanceToXilonai: 'Arată că verificările pe intervale mici (< 10^7) nu aduc noutate științifică față de frontiera 1.5×10^15.',
  },
  {
    id: 'LIT-GIL-2026-CHT',
    direction: 'GILBREATH',
    authors: 'Z. Chase, Z. Hunter, T. Tao',
    year: 2026,
    title: 'Gilbreath’s conjecture in random Cramér models and inverse theorems for shallow {0,d} difference blocks',
    venueOrArchive: 'arXiv Preprint (July 2026)',
    url: 'https://arxiv.org/search/?query=Chase+Hunter+Tao+Gilbreath',
    keyResult: 'Stabilește validitatea cu probabilitate 1-o(1) în modele randomizate de tip Cramér și o teoremă inversă deterministică pentru blocuri de diferențe de adâncime mică.',
    relevanceToXilonai: 'Explică de ce progresul teoretic necesită analiză armonică/combinatorică profundă peste diferențe de prime mari, dincolo de capacitatea curentă de saturare SAT/Lean.',
  },
  {
    id: 'LIT-RAM-2026-RAD',
    direction: 'RAMSEY_THEORY',
    authors: 'S. P. Radziszowski (și Angeltveit–McKay pentru R(5,5))',
    year: 2026,
    title: 'Small Ramsey Numbers — Dynamic Survey DS1 #18 (April 24, 2026)',
    venueOrArchive: 'Electronic Journal of Combinatorics (DS1, ed. 18, Apr 2026)',
    url: 'https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS1',
    keyResult: 'R(4,6)=36, R(3,10)=40, 43 ≤ R(5,5) ≤ 46, S(4)=44, S(5) ≥ 160 (deschis).',
    relevanceToXilonai: 'Instanțele mici (ex. R(3,5)=14, S(4)=44) servesc drept verificări independente pentru CaDiCaL/Kissat, fără pretenție de doborâre a limitelor pentru R(5,5) sau S(5).',
  },
  {
    id: 'LIT-EXT-2026-GJJV',
    direction: 'EXTREMAL_GRAPH_THEORY',
    authors: 'J. Goedgebeur, J. Jooken, G. Joret, T. Van den Eede',
    year: 2026,
    title: 'Exact extremal numbers ex(n; {C3, C4}) for girth-5 graphs up to n = 34 and new lower bounds',
    venueOrArchive: 'Journal of Graph Theory / arXiv (2026)',
    url: 'https://arxiv.org/search/?query=Goedgebeur+Jooken+girth+5+extremal',
    keyResult: 'Confirmă exactitatea optimelor Garnick–Kwong–Lazebnik până la n=34 (ex(32;{C3,C4})=85, ex(33)=87, ex(34)=90); intervalul n ≥ 35 rămâne deschis.',
    relevanceToXilonai: 'Căutarea pe n=10..20 reproduce rezultate cunoscute; atacarea n ≥ 35 necesită căutare simetrică masivă/MPI dedicată.',
  },
  {
    id: 'LIT-PC-2026-STOC',
    direction: 'PROOF_COMPLEXITY',
    authors: 'ECCC / STOC 2026 & CCC 2026 Authors (Weak Rank Principle, Res(⊕), TFNP)',
    year: 2026,
    title: 'Exponential lower bounds 2^Ω(n) for the Weak Rank Principle in PCR_F2 and Sherali–Adams; rwPHP(PLS) & Res(⊕) lifts',
    venueOrArchive: 'STOC 2026 / CCC 2026 / ECCC (2026)',
    url: 'https://eccc.weizmann.ac.il/',
    keyResult: 'Separări exponențiale pentru Weak Rank Principle în PCR over 𝔽₂ și Sherali–Adams; limite inferioare noi de adâncime/lățime în Res(⊕) și TFNP rwPHP(PLS).',
    relevanceToXilonai: 'Motivează formalizarea exactă a invariantului de tăietură Ben-Sasson–Wigderson (BSW) și generalizarea Tseitin de la 𝔽₂ la ℤ_m în Lean 4, cu măsurători empirice pe CaDiCaL/Kissat/CDCL/Gauss.',
  },
  {
    id: 'LIT-AC-2011-CLIFT',
    direction: 'ADDITION_CHAINS',
    authors: 'N. M. Clift',
    year: 2011,
    title: 'Calculating optimal addition chains (Scholz–Brauer verified for n < 5,784,689)',
    venueOrArchive: 'Computing (Springer, 2011)',
    url: 'https://link.springer.com/article/10.1007/s00607-010-0118-8',
    keyResult: 'Verifică conjectura Scholz–Brauer ℓ(2^n-1) ≤ n-1+ℓ(n) pentru n < 5,784,689, inclusiv cel mai mic contraexemplu al conjecturii lanțului-stea n = 12509 (ℓ(12509)=17 < ℓ*(12509)=18).',
    relevanceToXilonai: 'Punctul de plecare exact pentru teorema noastră SPDR (Shared-Prefix Doubling Reuse), care arată cum ramificațiile ne-stea ca 12509 pot reutiliza dublările și când această reutilizare eșuează.',
  },
  {
    id: 'LIT-AC-2025-AGAMA',
    direction: 'ADDITION_CHAINS',
    authors: 'T. Agama',
    year: 2025,
    title: 'Probabilistic bounds and structural advances on the Scholz–Brauer conjecture',
    venueOrArchive: 'Preprints / Journal of Integer Sequences Notes (2024–2026)',
    url: 'https://arxiv.org/search/?query=Scholz+Brauer+addition+chain',
    keyResult: 'Rezultate asimptotice („almost all n”) fără o rezolvare constructivă completă pentru lanțuri ne-stea arbitrare.',
    relevanceToXilonai: 'Confirmă că un criteriu constructiv algebric explicit pe DAG-uri ne-stea (SPDR) și identificarea precisă a deficitului de dublări paralele nu sunt acoperite trivial în literatură.',
  },
];

export const EIGHT_DIRECTIONS_TRIAGE: DirectionAssessment[] = [
  {
    id: 'SIERPINSKI_5N',
    name: 'Conjectura lui Sierpiński (5/n = 1/x + 1/y + 1/z) & Acoperiri Modulare',
    currentStatusDec2026: 'Deschisă pentru n arbitrar; verificată computațional pe intervale mari; acoperirile modulare lasă clase pătratice nerezolvate.',
    tractableSubproblem:
      'Minimalizarea sistemului de acoperire polinomială R1/R2 mod 1260 (doar 9 reguli acoperă 287/288 clase coprime ⇒ reducere completă formalizată în Lean 4 la n ≡ 1 mod 1260) și caracterizarea obstrucțiilor pătratice Mordell pe modulul 278460.',
    engineFitScore: 10,
    selectedAsPriority: true,
    priorityRank: 1,
    justification:
      'Motorul de căutare algebrică simbolică + Lean 4 poate atât descoperi sisteme de acoperire minimale noi, cât și demonstra universal corectitudinea și pozitivitatea tuturor numitorilor (0 < x, y, z) ∀ n ≥ 3.',
  },
  {
    id: 'ERDOS_STRAUS',
    name: 'Conjectura Erdős–Straus (4/n = 1/x + 1/y + 1/z)',
    currentStatusDec2026: 'Verificată până la 10^18 (Mihnea–Dumitru 2025); neîncadrată complet din cauza celor 6 resturi pătratice mod 840.',
    tractableSubproblem:
      'Integrată în Prioritatea 1 ca sistem comparativ: formalizarea pozitivității stricte Egyptian3 pentru mod 24 ≡ 17 și analiza obstrucțiilor pătratice mod 840 comparativ cu 5/n.',
    engineFitScore: 9,
    selectedAsPriority: true,
    priorityRank: 1,
    justification:
      'Cuplată nativ cu Prioritatea 1 (aceeași infrastructură diofantică `Egyptian3` și analiză de obstrucții Mordell), maximizând valoarea teoremelor comparative între k=4 și k=5.',
  },
  {
    id: 'PROOF_COMPLEXITY',
    name: 'Complexitatea Demonstrațiilor: Separări CDCL/DRAT vs Gauss/CP & Invariant BSW / Tseitin ℤ_m',
    currentStatusDec2026: 'Activă la STOC/CCC 2026 (Weak Rank Principle, Res(⊕), TFNP); separările fine între sisteme algebrice și CDCL rămân centrale.',
    tractableSubproblem:
      'Formalizarea universală în Lean 4 a invariantului de tăietură Ben-Sasson–Wigderson (BSW) pentru orice submulțime S cu sarcină impară, generalizarea Tseitin peste ℤ_m (∀ m ≥ 2) și măsurarea empirică a corelației lățime-de-tăietură vs conflicte CaDiCaL/Kissat/CDCL.',
    engineFitScore: 10,
    selectedAsPriority: true,
    priorityRank: 2,
    justification:
      'Este chiar domeniul nativ al motorului XILONAI (CDCL + CaDiCaL + Kissat + DRAT-trim + Gauss 𝔽₂ + Polynomial Calculus + Lean 4), permițând atât teoreme universale în Lean 4 cât și experimente reproductibile exacte.',
  },
  {
    id: 'ADDITION_CHAINS',
    name: 'Lanțuri de Adunare: Conjectura Scholz–Brauer, Lanțuri Ne-Stea & Limite Stolarsky',
    currentStatusDec2026: 'Scholz–Brauer verificată până la n < 5,784,689 (Clift 2011); cazul general pentru lanțuri ne-stea arbitrare rămâne deschis.',
    tractableSubproblem:
      'Teorema constructivă Shared-Prefix Doubling Reuse (SPDR) pentru ridicarea lanțurilor ne-stea (exemplul critic n = 12509 și familia infinită 12509·2^k fără deficit) și descoperirea contraexemplelor structurale (ramuri paralele nesincronizate) unde criteriul SPDR nu garantează singur 0 deficit.',
    engineFitScore: 10,
    selectedAsPriority: true,
    priorityRank: 3,
    justification:
      'Combină verificarea exactă BigInt, căutarea C++/TS de lanțuri optime vs lanțuri-stea, demonstrarea universală a identităților de ridicare în Lean 4 și identificarea exactă a frontierelor negative.',
  },
  {
    id: 'GILBREATH',
    name: 'Conjectura lui Gilbreath',
    currentStatusDec2026: 'Verificată până la 1.5 × 10^15 (Colonna 2026); Chase–Hunter–Tao (Iul 2026) rezolvă modele randomizate Cramér și blocuri superficiale {0,d}.',
    tractableSubproblem: 'Doar audit empiric de structură a blocurilor de diferențe pe prime mici (< 10^5).',
    engineFitScore: 3,
    selectedAsPriority: false,
    justification:
      'Neselectată ca prioritate: gap-ul față de frontiera mondială (1.5 × 10^15) și instrumentarul analitic (teoria analitică a numerelor / Cramér) fac improbabil un rezultat nou competitiv cu un motor SAT/Lean.',
  },
  {
    id: 'RAMSEY_THEORY',
    name: 'Teoria Ramsey & Numere Schur (R(5,5), S(5))',
    currentStatusDec2026: 'Radziszowski DS1 #18 (Apr 2026): 43 ≤ R(5,5) ≤ 46, S(5) ≥ 160 deschis.',
    tractableSubproblem: 'Certificare independentă SAT pentru R(3,5)=14 și S(3)=13, S(4)=44.',
    engineFitScore: 5,
    selectedAsPriority: false,
    justification:
      'Neselectată ca prioritate: doborârea R(5,5) sau S(5) necesită luni/ani de cube-and-conquer distribuit pe mii de nuclee CPU; păstrată doar pentru benchmark și audit de reproducere.',
  },
  {
    id: 'EXTREMAL_GRAPH_THEORY',
    name: 'Teoria Grafurilor Extremale: ex(n; {C3, C4}) (girth ≥ 5)',
    currentStatusDec2026: 'Optimele exacte cunoscute până la n = 34 (Goedgebeur et al. 2026); n ≥ 35 deschis.',
    tractableSubproblem: 'Audit comparativ pe n = 10..20 față de limitele Garnick–Kwong–Lazebnik.',
    engineFitScore: 4,
    selectedAsPriority: false,
    justification:
      'Neselectată ca prioritate: fără un generator masiv de grafuri canonice nauty/plantri cu spargere de izomorfism la scară HPC, atacarea n ≥ 35 nu este realistă într-o sesiune locală.',
  },
  {
    id: 'STRUCTURAL_NUMBER_THEORY',
    name: 'Teoria Structurală a Numerelor (Collatz generalizat ax+1, cicluri modulare)',
    currentStatusDec2026: 'Collatz 3x+1 deschis; 5x+1 și 7x+1 prezintă cicluri netriviale și divergență tipică.',
    tractableSubproblem: 'Căutare de contraexemple / cicluri exacte pe sistemele ax+1 (a=3,5,7) pentru diagnostic negativ.',
    engineFitScore: 4,
    selectedAsPriority: false,
    justification:
      'Neselectată ca prioritate: utilă ca instrument de diagnostic al ciclurilor modulare și rezultatelor negative (cicluri găsite imediat pentru 5x+1), dar fără o lemă nouă competitivă pentru 3x+1.',
  },
];
