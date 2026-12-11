-- XILONAI — Formalizarea în Lean 4.14.0 a Regulilor Matematice Universale ale Motorului
-- Zero `sorry`, zero `axiom`, zero `admit`. Toate teoremele sunt cuantificate universal (`∀`).

namespace XilonaiRules

-- ============================================================================
-- 1. LANȚURI DE ADUNARE, PONDERE HAMMING ȘI CONSERVAREA TRANSPORTURILOR (KUMMER)
-- ============================================================================

theorem pow2_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    omega

/-- Ponderea Hamming H(n) pentru orice număr natural n : Nat -/
def hammingWeight (n : Nat) : Nat :=
  if h : n = 0 then 0
  else
    have _ : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    n % 2 + hammingWeight (n / 2)
termination_by n

theorem hamming_zero : hammingWeight 0 = 0 := by
  unfold hammingWeight
  rfl

theorem hamming_unfold (n : Nat) (h : n ≠ 0) :
    hammingWeight n = n % 2 + hammingWeight (n / 2) := by
  conv => lhs; unfold hammingWeight
  simp [h]

theorem hamming_double (n : Nat) : hammingWeight (2 * n) = hammingWeight n := by
  by_cases h : n = 0
  · subst h
    simp [hamming_zero]
  · have h2 : 2 * n ≠ 0 := by omega
    rw [hamming_unfold (2 * n) h2]
    have hm : (2 * n) % 2 = 0 := by omega
    have hd : (2 * n) / 2 = n := by omega
    rw [hm, hd]
    omega

theorem hamming_double_succ (n : Nat) : hammingWeight (2 * n + 1) = hammingWeight n + 1 := by
  have h1 : 2 * n + 1 ≠ 0 := by omega
  rw [hamming_unfold (2 * n + 1) h1]
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  rw [hm, hd]
  omega

theorem hamming_bit_decomp (n : Nat) :
    hammingWeight n = hammingWeight (n / 2) + n % 2 := by
  have hmod : n = 2 * (n / 2) + n % 2 := by omega
  conv => lhs; rw [hmod]
  by_cases hp : n % 2 = 0
  · rw [hp, Nat.add_zero, hamming_double, Nat.add_zero]
  · have hp1 : n % 2 = 1 := by omega
    rw [hp1, hamming_double_succ]

/-- Numărul exact de transporturi binare K(x, y) cu bit de transport inițial c ∈ {0,1} -/
def carryCount (x y c : Nat) : Nat :=
  if h : x = 0 ∧ y = 0 then 0
  else
    have _ : x / 2 + y / 2 < x + y := by
      have hpos : 0 < x + y := by omega
      omega
    let nextC := (x % 2 + y % 2 + c) / 2
    nextC + carryCount (x / 2) (y / 2) nextC
termination_by x + y

theorem carryCount_zero (c : Nat) : carryCount 0 0 c = 0 := by
  unfold carryCount
  simp

theorem carryCount_step (x y c : Nat) (h : ¬(x = 0 ∧ y = 0)) :
    carryCount x y c = (x % 2 + y % 2 + c) / 2 + carryCount (x / 2) (y / 2) ((x % 2 + y % 2 + c) / 2) := by
  conv => lhs; unfold carryCount
  simp [h]

theorem kummer_carry_conservation_aux (n : Nat) :
    ∀ x y c : Nat, x + y ≤ n → c ≤ 1 →
      hammingWeight (x + y + c) + carryCount x y c = hammingWeight x + hammingWeight y + c := by
  induction n with
  | zero =>
    intro x y c hle hc
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst hx hy
    rw [carryCount_zero, hamming_zero]
    cases c with
    | zero => simp [hamming_zero]
    | succ c' =>
      have hc0 : c' = 0 := by omega
      subst hc0
      have h1 : 0 + 0 + 1 = 2 * 0 + 1 := rfl
      rw [h1, hamming_double_succ, hamming_zero]
  | succ k ih =>
    intro x y c hle hc
    by_cases hxy0 : x = 0 ∧ y = 0
    · obtain ⟨hx, hy⟩ := hxy0
      subst hx hy
      rw [carryCount_zero, hamming_zero]
      cases c with
      | zero => simp [hamming_zero]
      | succ c' =>
        have hc0 : c' = 0 := by omega
        subst hc0
        have h1 : 0 + 0 + 1 = 2 * 0 + 1 := rfl
        rw [h1, hamming_double_succ, hamming_zero]
    · have hposSum : 0 < x + y := by omega
      have hsub : x / 2 + y / 2 ≤ k := by omega
      let nextC := (x % 2 + y % 2 + c) / 2
      have hnextC : nextC ≤ 1 := by
        dsimp [nextC]
        omega
      have ihApp := ih (x / 2) (y / 2) nextC hsub hnextC
      have hcarry : carryCount x y c = nextC + carryCount (x / 2) (y / 2) nextC :=
        carryCount_step x y c hxy0
      have hdivSum : (x + y + c) / 2 = x / 2 + y / 2 + nextC := by
        dsimp [nextC]
        omega
      have hwSum : hammingWeight (x + y + c) = hammingWeight (x / 2 + y / 2 + nextC) + (x + y + c) % 2 := by
        rw [hamming_bit_decomp (x + y + c), hdivSum]
      have hwX : hammingWeight x = hammingWeight (x / 2) + x % 2 := hamming_bit_decomp x
      have hwY : hammingWeight y = hammingWeight (y / 2) + y % 2 := hamming_bit_decomp y
      have hbitRel : (x + y + c) % 2 + 2 * nextC = x % 2 + y % 2 + c := by
        dsimp [nextC]
        omega
      rw [hcarry, hwSum, hwX, hwY]
      omega

/-- Teorema Universală a lui Kummer pentru adunarea binară (valabilă ∀ x y : Nat):
    H(x + y) + K(x, y) = H(x) + H(y). -/
theorem kummer_binary_carry_conservation (x y : Nat) :
    hammingWeight (x + y) + carryCount x y 0 = hammingWeight x + hammingWeight y := by
  have h := kummer_carry_conservation_aux (x + y) x y 0 (Nat.le_refl _) (by omega)
  simpa using h

/-- Teorema Universală a Saltului Constructiv Brauer pentru 2^k - 1 (valabilă ∀ k d : Nat):
    (2^k - 1) · 2^d + (2^d - 1) = 2^(k + d) - 1. -/
theorem brauer_block_lifting_rule (k d : Nat) :
    (2 ^ k - 1) * 2 ^ d + (2 ^ d - 1) = 2 ^ (k + d) - 1 := by
  have hkpos : 1 ≤ 2 ^ k := pow2_pos k
  have hdpos : 1 ≤ 2 ^ d := pow2_pos d
  have hpow : 2 ^ k * 2 ^ d = 2 ^ (k + d) := (Nat.pow_add 2 k d).symm
  have hdist : (2 ^ k - 1) * 2 ^ d + 2 ^ d = 2 ^ k * 2 ^ d := by
    calc
      (2 ^ k - 1) * 2 ^ d + 2 ^ d
          = (2 ^ k - 1) * 2 ^ d + 1 * 2 ^ d := by rw [Nat.one_mul]
      _ = (2 ^ k - 1 + 1) * 2 ^ d := by rw [← Nat.add_mul]
      _ = 2 ^ k * 2 ^ d := by rw [Nat.sub_add_cancel hkpos]
  omega

/-- Ponderea Hamming a numerelor Mersenne 2^k - 1 este exact k (∀ k : Nat). -/
theorem hamming_mersenne (k : Nat) : hammingWeight (2 ^ k - 1) = k := by
  induction k with
  | zero =>
    change hammingWeight 0 = 0
    exact hamming_zero
  | succ k ih =>
    have hk : 1 ≤ 2 ^ k := pow2_pos k
    have hstep : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have hp : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    rw [hstep, hamming_double_succ, ih]

/-- Invarianța ponderii Hamming la înmulțirea cu puteri ale lui 2 (∀ a k : Nat). -/
theorem hamming_mul_pow2 (a k : Nat) : hammingWeight (a * 2 ^ k) = hammingWeight a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hmul : a * (2 ^ k * 2) = 2 * (a * 2 ^ k) := by
      rw [Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
    rw [hp, hmul, hamming_double, ih]

/-- Aditivitatea ponderii Hamming în absența transporturilor binare (∀ x y : Nat). -/
theorem hamming_add_of_zero_carries (x y : Nat) (h : carryCount x y 0 = 0) :
    hammingWeight (x + y) = hammingWeight x + hammingWeight y := by
  have hk := kummer_binary_carry_conservation x y
  omega

/-- La orice pas de dublare în lanțurile de adunare, transporturile egalează ponderea Hamming:
    ∀ a : Nat, K(a, a) = H(a), deci ΔH = 0 exact. -/
theorem carryCount_self (a : Nat) : carryCount a a 0 = hammingWeight a := by
  have hk := kummer_binary_carry_conservation a a
  have h2 : a + a = 2 * a := by omega
  rw [h2, hamming_double] at hk
  omega

-- ============================================================================
-- 2. REGULILE DE CORECTITUDINE ALE MOTORULUI SAT / REZOLUȚIE / RUP
-- ============================================================================

def evalLit (v : Nat → Bool) (l : Int) : Bool :=
  if l > 0 then v l.natAbs
  else if l < 0 then !(v l.natAbs)
  else false

def evalClause (v : Nat → Bool) : List Int → Bool
  | [] => false
  | l :: ls => evalLit v l || evalClause v ls

def evalCnf (v : Nat → Bool) : List (List Int) → Bool
  | [] => true
  | c :: cs => evalClause v c && evalCnf v cs

theorem evalLit_neg (v : Nat → Bool) (l : Int) (hl : l ≠ 0) :
    evalLit v (-l) = !(evalLit v l) := by
  unfold evalLit
  have hnat : (-l).natAbs = l.natAbs := Int.natAbs_neg l
  rw [hnat]
  by_cases hp : l > 0
  · have hnp : ¬(-l > 0) := by omega
    have hnn : -l < 0 := by omega
    simp [hp, hnp, hnn]
  · have hlt : l < 0 := by omega
    have hnp : -l > 0 := by omega
    have hnot : ¬(l > 0) := hp
    simp [hnot, hlt, hnp]

theorem evalClause_append (v : Nat → Bool) (c1 c2 : List Int) :
    evalClause v (c1 ++ c2) = (evalClause v c1 || evalClause v c2) := by
  induction c1 with
  | nil => simp [evalClause]
  | cons a t ih =>
    simp [evalClause, ih, Bool.or_assoc]

/-- Corectitudinea universală a regulii de Rezoluție (∀ v l c1 c2). -/
theorem resolution_rule_sound (v : Nat → Bool) (l : Int) (c1 c2 : List Int) (hl : l ≠ 0)
    (h1 : evalClause v (l :: c1) = true) (h2 : evalClause v ((-l) :: c2) = true) :
    evalClause v (c1 ++ c2) = true := by
  rw [evalClause_append]
  have h1' : evalLit v l = true ∨ evalClause v c1 = true := by
    simpa [evalClause, Bool.or_eq_true] using h1
  have h2' : evalLit v (-l) = true ∨ evalClause v c2 = true := by
    simpa [evalClause, Bool.or_eq_true] using h2
  rw [evalLit_neg v l hl] at h2'
  cases hlval : evalLit v l <;> simp_all

/-- Corectitudinea universală a propagării unitare (∀ v l c). -/
theorem unit_propagation_sound (v : Nat → Bool) (l : Int) (c : List Int) (hl : l ≠ 0)
    (hu : evalClause v [l] = true) (hc : evalClause v ((-l) :: c) = true) :
    evalClause v c = true := by
  have hu' : evalLit v l = true := by
    simpa [evalClause] using hu
  have hc' : evalLit v (-l) = true ∨ evalClause v c = true := by
    simpa [evalClause, Bool.or_eq_true] using hc
  rw [evalLit_neg v l hl, hu'] at hc'
  simpa using hc'

/-- Dacă o formulă implică RUP/semantic o clauză și ea conține clauza vidă, nu există model. -/
theorem empty_clause_implies_unsat (v : Nat → Bool) (f : List (List Int))
    (hempty : [] ∈ f) (hsat : evalCnf v f = true) : False := by
  induction f with
  | nil => contradiction
  | cons c cs ih =>
    simp [evalCnf, Bool.and_eq_true] at hsat
    cases hempty with
    | head =>
      simp [evalClause] at hsat
    | tail _ hmem =>
      exact ih hmem hsat.2

-- ============================================================================
-- 3. REGULA DUALĂ FARKAS / COMBINATORICA INEGALITĂȚILOR ÎN `Int`
-- ============================================================================

/-- Corectitudinea pasului de agregare Farkas pe multiplicatori nenegativi (∀ a b y : Int). -/
theorem farkas_nonneg_scale_le (a b y : Int) (hy : 0 ≤ y) (hab : a ≤ b) :
    y * a ≤ y * b :=
  Int.mul_le_mul_of_nonneg_left hab hy

theorem farkas_dual_contradiction (lhs rhs : Int)
    (hNonNegLhs : 0 ≤ lhs) (hLe : lhs ≤ rhs) (hStrictNegRhs : rhs < 0) : False := by
  omega

end XilonaiRules
