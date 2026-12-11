export interface LiteratureReference {
  id: string;
  authors: string;
  year: number;
  title: string;
  venue: string;
  significance: string;
}

export interface FormalBarrier {
  id: string;
  name: string;
  authorsYear: string;
  formalStatement: string;
  consequence: string;
  evasionStrategy: string;
}

export interface OpenSubproblem {
  id: string;
  title: string;
  status: string;
  barrierStatus: string;
  description: string;
  concreteObjective: string;
  targetModule: 'sat-cdcl' | 'scaling' | 'algebra-lean';
}

export const VERIFIED_LITERATURE: LiteratureReference[] = [
  {
    id: 'cook-1971',
    authors: 'Stephen A. Cook',
    year: 1971,
    title: 'The Complexity of Theorem-Proving Procedures',
    venue: 'Proceedings of the 3rd Annual ACM Symposium on Theory of Computing (STOC)',
    significance: 'Demonstrează că SAT este NP-completă prin reducere generică de la orice mașină Turing nedeterministă.',
  },
  {
    id: 'karp-1972',
    authors: 'Richard M. Karp',
    year: 1972,
    title: 'Reducibility among Combinatorial Problems',
    venue: 'Complexity of Computer Computations (Plenum Press)',
    significance: 'Stabilește NP-completitudinea a 21 de probleme combinatorice și de optimizare fundamentale (CLIQUE, 3-SAT, Vertex Cover, TSP).',
  },
  {
    id: 'levin-1973',
    authors: 'Leonid A. Levin',
    year: 1973,
    title: 'Universal Sequential Search Problems (Универсальные задачи перебора)',
    venue: 'Problemy Peredachi Informatsii 9(3)',
    significance: 'Formulează independent problemele universale de căutare și optimizează căutarea universală.',
  },
  {
    id: 'cook-reckhow-1979',
    authors: 'Stephen A. Cook, Robert A. Reckhow',
    year: 1979,
    title: 'The Relative Efficiency of Propositional Proof Systems',
    venue: 'Journal of Symbolic Logic 44(1)',
    significance: 'Demonstrează echivalența fundamentală: NP = co-NP dacă și numai dacă există un sistem de demonstrație propozițional polinomial mărginit.',
  },
  {
    id: 'haken-1985',
    authors: 'Armin Haken',
    year: 1985,
    title: 'The Intractability of Resolution',
    venue: 'Theoretical Computer Science 39',
    significance: 'Prima limită inferioară exponențială 2^Ω(n) pentru Rezoluție generală pe Principiul Cutiei (PHP_n^{n+1}).',
  },
  {
    id: 'razborov-1985',
    authors: 'Alexander A. Razborov',
    year: 1985,
    title: 'Lower Bounds for the Monotone Complexity of Some Boolean Functions',
    venue: 'Doklady Akademii Nauk SSSR 281',
    significance: 'Limite inferioare superpolinomiale pentru circuite monotone pe problema CLIQUE prin metoda aproximației.',
  },
  {
    id: 'cook-cmi-2000',
    authors: 'Stephen A. Cook',
    year: 2000,
    title: 'The P versus NP Problem (Official Clay Mathematics Institute Problem Description)',
    venue: 'Clay Mathematics Institute Millennium Prize Problems',
    significance: 'Formularea oficială a problemei de 1.000.000 $ în termenii mașinilor Turing, a claselor P, NP și a verificabilității polinomiale.',
  },
  {
    id: 'williams-2014',
    authors: 'R. Ryan Williams',
    year: 2014,
    title: 'Nonuniform ACC Circuit Lower Bounds',
    venue: 'Journal of the ACM 61(1)',
    significance: 'Demonstrează NEXP ⊈ ACC⁰ conectând algoritmii mai rapizi decât 2ⁿ (SAT/circuit analysis) de limitele inferioare de circuite.',
  },
];

export const FORMAL_BARRIERS: FormalBarrier[] = [
  {
    id: 'relativization',
    name: 'Relativizarea',
    authorsYear: 'Baker, Gill, Solovay (1975)',
    formalStatement: 'Există oracole A și B astfel încât Pᴬ = NPᴬ și Pᴮ ≠ NPᴮ.',
    consequence:
      'Orice argument bazat exclusiv pe simulare universală sau diagonalizare pas-cu-pas (care rămâne identic în prezența unui oracol arbitrar) nu poate decide P vs NP.',
    evasionStrategy:
      'Utilizarea proprietăților ne-relativizante ale calculului concret: aritmetizarea locală, structura algebrică a porților sau complexitatea demonstrațiilor propoziționale.',
  },
  {
    id: 'natural-proofs',
    name: 'Demonstrațiile Naturale (Natural Proofs)',
    authorsYear: 'Razborov, Rudich (1997)',
    formalStatement:
      'Sub existența generatorilor pseudo-aleatori exponențial siguri, nicio proprietate a funcțiilor booleene care este simultan Constructivă (decidabilă în 2^{O(n)}) și Largă (valabilă pentru ≥ 2^{-O(n)} din funcții) nu poate separa P/poly de NP.',
    consequence:
      'Aproape toate tehnicile clasice combinatorice pentru circuite (AC⁰, ACC⁰, monotone) întâmpină această barieră în încercarea de a separa P/poly de NP.',
    evasionStrategy:
      'În Proof Complexity, limitele inferioare pentru sisteme restrânse (Rezoluție, PC, Cutting Planes) nu separă P/poly de NP și pot fi demonstrate necondiționat fără a lovi bariera Natural Proofs; totuși, extinderea către sisteme puternice (Frege / Extended Frege) rămâne strâns legată de limitele inferioare pentru circuite și de interpolarea fezabilă.',
  },
  {
    id: 'algebrization',
    name: 'Algebrizarea',
    authorsYear: 'Aaronson, Wigderson (2008)',
    formalStatement:
      'Extinde relativizarea către extensii multilinear-algebrice ale oracolelor: tehnicile de aritmetizare standard (ex. IP = PSPACE) nu pot separa P de NP.',
    consequence:
      'Necesită tehnici sensibile la reprezentarea concretă a porților sau a derivărilor logice (non-algebrizante), cum sunt separările între sisteme de demonstrație sau circuite locale.',
    evasionStrategy:
      'Analiza fină a lățimii/gradului în sisteme algebrice restrânse (Polynomial Calculus, Sum-of-Squares) comparate cu Rezoluția RUP și tăieturile Gomory/Cutting Planes.',
  },
];

export const XILONAI_OPEN_SUBPROBLEMS: OpenSubproblem[] = [
  {
    id: 'proof-complexity-separation',
    title: 'Separări între Rezoluție (CDCL/RUP), Sisteme Algebrice (𝔽₂ / PC) și Cutting Planes',
    status: 'Direcție principală recomandată',
    barrierStatus: 'Sistemele restrânse (Rezoluție, PC, Cutting Planes) admit limite inferioare necondiționate, dar extinderea la Frege/Extended Frege se lovește de dificultățile circuitelor generale.',
    description:
      'Compararea cantitativă a lungimii certificatelor RUP emise de algoritmi CDCL reali cu dimensiunea dovezilor în sisteme algebrice peste 𝔽₂ și sisteme de inegalități liniare întregi (Cutting Planes / Farkas).',
    concreteObjective:
      'Identificarea familiilor parametrice și a structurilor de graf (de ex. expandere vs. grafuri cu lățime de arbore mică) pe care Rezoluția RUP explodează empiric, în timp ce eliminarea Gaussiană în 𝔽₂ sau certificatele Farkas peste ℚ rămân polinomiale.',
    targetModule: 'sat-cdcl',
  },
  {
    id: 'extremal-combinatorics-counterexamples',
    title: 'Căutare exhaustivă de structuri combinatorice extremale (Grafuri fără K₃, Colorare, Turán/Ramsey)',
    status: 'Subproblemă combinatorică activă',
    barrierStatus: 'Verificabilă complet prin certificate finite și traduceri SAT/Lean 4 (fără sorry)',
    description:
      'Testarea automată a conjecturilor combinatorice privind tranzițiile de fază dintre tractabilitate și intractabilitate pe grafuri mici (ex. granița 3-colorabilității pe grafuri fără triunghiuri).',
    concreteObjective:
      'Enumerare cu tăiere exactă (branch-and-prune) pentru a confirma rezultate negative pe n mic sau a izola contraexemple minimale convertibile în formule DIMACS.',
    targetModule: 'scaling',
  },
  {
    id: 'exact-farkas-cutting-planes',
    title: 'Certificate exacte în ℚ (Lema Farkas) și decalajul dintre relaxarea LP și ILP',
    status: 'Subproblemă de optimizare formală',
    barrierStatus: 'Aritmetică rațională exactă (BigInt) cu verificator primal/dual independent',
    description:
      'Studiul sistemelor de inegalități liniare unde relaxarea continuă este fezabilă în timp polinomial, dar restricțiile de integralitate induc infezabilitate sau decalaje structurale exploatabile în sisteme Cutting Planes.',
    concreteObjective:
      'Generarea certificatelor duale Farkas verificate independent în ℚ și formalizarea specificațiilor pentru export SMT-LIB v2 / Lean 4.',
    targetModule: 'algebra-lean',
  },
];
