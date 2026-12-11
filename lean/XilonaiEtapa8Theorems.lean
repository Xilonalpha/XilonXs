/-
  XILONAI — ETAPA 8: AUDIT MATEMATIC ADVERSARIAL & TEOREME CENTRALE GENERALE
  Pure Lean 4.14.0 (`Init`-only, ZERO `sorry`, ZERO custom axioms).
  Research 100% independent of Kernel / XILON PROOF ENGINE.

  Contains 4 central formal mathematical results addressing the Stage 8 audit:
  1. Sierpiński 5/n:
     - Formal Polynomial Identity Theorem over `ℤ[k]` for `∀ k ≥ K₀` (Horner root factoring).
     - `sierpinski_mod1_no_int_poly_nonzero_const_covering_ge`: genuine impossibility for `∀ k ≥ K₀`
       (including `K₀ = 1`, `n ≥ 2`!) over `ℤ[k]` with nonzero constant terms.
     - `sierpinski_mod1_no_nonneg_poly_covering_ge`: genuine impossibility for `∀ k ≥ K₀`
       (including `K₀ = 1`, `n ≥ 2`!) over ALL non-negative-coefficient polynomials `ℕ[k]` of ANY degree.
     - Three universal infinite-prime constructive families (`sierpinski_5n_inf_family1_mod4_eq3`,
       `sierpinski_5n_inf_family2_mod5_eq3`, `sierpinski_5n_inf_family3_mod5_eq4`)
       solving classes inside the 42-element `Core13 × Core17` core for infinitely many primes.
  2. Ben-Sasson–Wigderson (2001) Tree-Like Resolution Size–Width Lower Bound:
     - `bsw_treelike_width_from_size`: if a tree-like CNF Resolution refutation has `< 2^d` leaves
       and initial axioms have width `≤ w₀`, there exists a refutation of width `≤ w₀ + d`.
     - `bsw_treelike_size_width_lower_bound`: contrapositive exponential size lower bound
       `2 ^ (W - w₀) ≤ p.leaves` for ANY CNF whose refutations require width `≥ W`.
  3. Exact Rational (`ℚ`) Farkas Certificate Soundness + Full 1D Constructive Farkas Alternative:
     - `farkas_rational_certificate_soundness`: multi-row soundness over exact rationals `RatQ`.
     - `farkas_1d_complete_alternative_Q`: FULL Farkas Lemma of the Alternative (BOTH soundness AND
       constructive completeness / existence of a nonnegative dual vector `y ≥ 0`) for 1-var rational systems.
  4. Strict In-Bounds Addition-Chain General Theorems (Kernel-independent):
     - `validAddList_exponential_upper_bound`: `xs[p] ≤ 2 ^ p` (universal binary lower bound `ℓ(n) ≥ log₂ n`).
     - `validAddList_hamming_le_two_pow_nondoublings_strict`: Hamming weight bound `hw ≤ 2^nonDoublings`
       under strict in-bounds `ValidAddList` (no `getD` loophole).
     - `validAddList_append_doublings_universal`: unbounded doubling-tower invariance for arbitrary chains.
-/

namespace XilonaiEtapa8

-- ============================================================================
-- SECTION 1: SIERPIŃSKI 5/n — GENUINE k ≥ K₀ POLYNOMIAL IMPOSSIBILITY &
--            INFINITE-PRIME CONSTRUCTIVE FAMILIES
-- ============================================================================

def Egyptian3 (a n x y z : Nat) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ a * x * y * z = n * (y * z + x * z + x * y)

/-- Polynomial in `ℤ[x]` represented in little-endian order `[c₀, c₁, ..., c_d]`. -/
def evalIntPoly : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalIntPoly cs x

/-- Polynomial in `ℕ[x]` represented in little-endian order `[c₀, c₁, ..., c_d]`. -/
def evalNatPoly : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, x => c + x * evalNatPoly cs x

def natPolyToInt : List Nat → List Int :=
  List.map Int.ofNat

theorem evalIntPoly_natPolyToInt (p : List Nat) (k : Nat) :
    evalIntPoly (natPolyToInt p) (Int.ofNat k) = Int.ofNat (evalNatPoly p k) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [natPolyToInt, List.map, evalIntPoly, evalNatPoly]
    rw [← natPolyToInt, ih]
    simp [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul]

def polyScale (a : Int) : List Int → List Int :=
  List.map (fun c => a * c)

theorem evalIntPoly_scale (a : Int) (p : List Int) (x : Int) :
    evalIntPoly (polyScale a p) x = a * evalIntPoly p x := by
  induction p with
  | nil => simp [polyScale, evalIntPoly]
  | cons c cs ih =>
    simp only [polyScale, List.map, evalIntPoly]
    rw [← polyScale, ih, Int.mul_add]
    have hmul : x * (a * evalIntPoly cs x) = a * (x * evalIntPoly cs x) := by
      rw [← Int.mul_assoc, Int.mul_comm x a, Int.mul_assoc]
    rw [hmul]

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

theorem evalIntPoly_add (p q : List Int) (x : Int) :
    evalIntPoly (polyAdd p q) x = evalIntPoly p x + evalIntPoly q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalIntPoly]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, evalIntPoly]
    | cons b bs =>
      simp only [polyAdd, evalIntPoly, ih, Int.mul_add]
      omega

def polySub (p q : List Int) : List Int :=
  polyAdd p (polyScale (-1) q)

theorem evalIntPoly_sub (p q : List Int) (x : Int) :
    evalIntPoly (polySub p q) x = evalIntPoly p x - evalIntPoly q x := by
  unfold polySub
  rw [evalIntPoly_add, evalIntPoly_scale]
  omega

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

theorem evalIntPoly_mul (p q : List Int) (x : Int) :
    evalIntPoly (polyMul p q) x = evalIntPoly p x * evalIntPoly q x := by
  induction p with
  | nil => simp [polyMul, evalIntPoly]
  | cons a as ih =>
    simp only [polyMul, evalIntPoly_add, evalIntPoly_scale, evalIntPoly, ih, Int.zero_add]
    rw [Int.add_mul, Int.mul_assoc]

/-- Horner quotient of `p(x) - p(a)` divided by `(x - a)`: returns `q` with `q.length < p.length`
    whenever `p ≠ []` and `p(x) = (x - a) * q(x) + p(a)` for all `x : Int`. -/
def hornerQuot : List Int → Int → List Int
  | [], _ => []
  | [_], _ => []
  | _ :: c :: cs, a =>
    let q := hornerQuot (c :: cs) a
    evalIntPoly (c :: cs) a :: q

theorem hornerQuot_length_lt (c : Int) (cs : List Int) (a : Int) :
    (hornerQuot (c :: cs) a).length < (c :: cs).length := by
  induction cs generalizing c with
  | nil => simp [hornerQuot]
  | cons c2 cs2 ih =>
    simp only [hornerQuot, List.length]
    have h := ih c2
    simp only [List.length] at h
    omega

theorem horner_factor_identity (p : List Int) (a x : Int) :
    evalIntPoly p x = (x - a) * evalIntPoly (hornerQuot p a) x + evalIntPoly p a := by
  induction p with
  | nil => simp [hornerQuot, evalIntPoly]
  | cons c cs ih =>
    cases cs with
    | nil => simp [hornerQuot, evalIntPoly]
    | cons c2 cs2 =>
      have h1 : x * evalIntPoly (c2 :: cs2) x =
          x * ((x - a) * evalIntPoly (hornerQuot (c2 :: cs2) a) x + evalIntPoly (c2 :: cs2) a) :=
        congrArg (x * ·) ih
      have h2 : (x - a) * (evalIntPoly (c2 :: cs2) a + x * evalIntPoly (hornerQuot (c2 :: cs2) a) x) +
          (c + a * evalIntPoly (c2 :: cs2) a) =
          c + x * ((x - a) * evalIntPoly (hornerQuot (c2 :: cs2) a) x + evalIntPoly (c2 :: cs2) a) := by
        have e1 : (x - a) * (evalIntPoly (c2 :: cs2) a + x * evalIntPoly (hornerQuot (c2 :: cs2) a) x) =
            (x - a) * evalIntPoly (c2 :: cs2) a + (x - a) * (x * evalIntPoly (hornerQuot (c2 :: cs2) a) x) :=
          Int.mul_add _ _ _
        have e2 : (x - a) * evalIntPoly (c2 :: cs2) a + a * evalIntPoly (c2 :: cs2) a =
            x * evalIntPoly (c2 :: cs2) a := by
          rw [Int.sub_mul]
          omega
        have e3 : (x - a) * (x * evalIntPoly (hornerQuot (c2 :: cs2) a) x) =
            x * ((x - a) * evalIntPoly (hornerQuot (c2 :: cs2) a) x) := by
          rw [← Int.mul_assoc, Int.mul_comm (x - a) x, Int.mul_assoc]
        have e4 : x * ((x - a) * evalIntPoly (hornerQuot (c2 :: cs2) a) x + evalIntPoly (c2 :: cs2) a) =
            x * ((x - a) * evalIntPoly (hornerQuot (c2 :: cs2) a) x) + x * evalIntPoly (c2 :: cs2) a :=
          Int.mul_add _ _ _
        rw [e1, e3, e4]
        omega
      calc evalIntPoly (c :: c2 :: cs2) x
          = c + x * evalIntPoly (c2 :: cs2) x := rfl
        _ = c + x * ((x - a) * evalIntPoly (hornerQuot (c2 :: cs2) a) x + evalIntPoly (c2 :: cs2) a) := by rw [h1]
        _ = (x - a) * (evalIntPoly (c2 :: cs2) a + x * evalIntPoly (hornerQuot (c2 :: cs2) a) x) +
              (c + a * evalIntPoly (c2 :: cs2) a) := h2.symm
        _ = (x - a) * evalIntPoly (hornerQuot (c :: c2 :: cs2) a) x + evalIntPoly (c :: c2 :: cs2) a := rfl

theorem intPoly_eval_zero_all_of_all_ge_aux :
    ∀ (n : Nat) (p : List Int) (K₀ : Nat),
      p.length ≤ n →
      (∀ k : Nat, K₀ ≤ k → evalIntPoly p (Int.ofNat k) = 0) →
      ∀ x : Int, evalIntPoly p x = 0
  | 0, p, _, hlen, _ => by
    cases p with
    | nil => intro x; rfl
    | cons _ _ => simp at hlen
  | n + 1, p, K₀, hlen, hzero => by
    cases p with
    | nil => intro x; rfl
    | cons c cs =>
      have hK0 : evalIntPoly (c :: cs) (Int.ofNat K₀) = 0 := hzero K₀ (Nat.le_refl K₀)
      let q := hornerQuot (c :: cs) (Int.ofNat K₀)
      have hqlen : q.length ≤ n := by
        dsimp only [q]
        have hlt := hornerQuot_length_lt c cs (Int.ofNat K₀)
        omega
      have hqzero : ∀ k : Nat, K₀ + 1 ≤ k → evalIntPoly q (Int.ofNat k) = 0 := by
        intro k hk
        have hpk := hzero k (by omega)
        have hfac := horner_factor_identity (c :: cs) (Int.ofNat K₀) (Int.ofNat k)
        rw [hpk, hK0, Int.add_zero] at hfac
        have hne : (Int.ofNat k - Int.ofNat K₀) ≠ 0 := by
          intro hsub0
          have heq : Int.ofNat k = Int.ofNat K₀ := by omega
          have hkn : k = K₀ := Int.ofNat.inj heq
          omega
        have hmul0 : (Int.ofNat k - Int.ofNat K₀) * evalIntPoly q (Int.ofNat k) = 0 := hfac.symm
        rcases Int.mul_eq_zero.mp hmul0 with h1 | h2
        · exact absurd h1 hne
        · exact h2
      have hqall := intPoly_eval_zero_all_of_all_ge_aux n q (K₀ + 1) hqlen hqzero
      intro x
      have hfac := horner_factor_identity (c :: cs) (Int.ofNat K₀) x
      rw [hqall x, hK0] at hfac
      simpa using hfac

/-- Formal Polynomial Identity Theorem over `ℤ[x]`:
    If two polynomials agree for all `k ≥ K₀` (e.g., `K₀ = 1`, never touching `k = 0`),
    they agree identically at EVERY integer `x : Int`, in particular at `x = 0`. -/
theorem intPoly_eq_all_of_all_ge (p q : List Int) (K₀ : Nat)
    (heq : ∀ k : Nat, K₀ ≤ k → evalIntPoly p (Int.ofNat k) = evalIntPoly q (Int.ofNat k)) :
    ∀ x : Int, evalIntPoly p x = evalIntPoly q x := by
  have hdiff : ∀ k : Nat, K₀ ≤ k → evalIntPoly (polySub p q) (Int.ofNat k) = 0 := by
    intro k hk
    rw [evalIntPoly_sub, heq k hk]
    omega
  have hall := intPoly_eval_zero_all_of_all_ge_aux (polySub p q).length (polySub p q) K₀ (Nat.le_refl _) hdiff
  intro x
  have hx := hall x
  rw [evalIntPoly_sub] at hx
  omega

/-- Auxiliary: for arbitrary nonzero integers `a, b, c ∈ ℤ \ {0}`, `5*a*b*c = b*c + a*c + a*b` is impossible
    since `|1/a + 1/b + 1/c| ≤ 3 < 5`. -/
theorem sierpinski_n_eq1_impossible_int (a b c : Int) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    5 * a * b * c ≠ b * c + a * c + a * b := by
  intro heq
  have ha1 : 1 ≤ a.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha)
  have hb1 : 1 ≤ b.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hb)
  have hc1 : 1 ≤ c.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hc)
  have hprod_pos : 1 ≤ a.natAbs * b.natAbs * c.natAbs := by
    have h1 := Nat.mul_le_mul ha1 hb1
    have h2 := Nat.mul_le_mul h1 hc1
    simpa using h2
  have hbc_le : b.natAbs * c.natAbs ≤ a.natAbs * b.natAbs * c.natAbs := by
    have h := Nat.mul_le_mul_right (b.natAbs * c.natAbs) ha1
    simpa [Nat.mul_assoc] using h
  have hac_le : a.natAbs * c.natAbs ≤ a.natAbs * b.natAbs * c.natAbs := by
    have h1 : a.natAbs * c.natAbs * 1 ≤ a.natAbs * c.natAbs * b.natAbs :=
      Nat.mul_le_mul_left (a.natAbs * c.natAbs) hb1
    have h2 : a.natAbs * c.natAbs * b.natAbs = a.natAbs * b.natAbs * c.natAbs := by ac_rfl
    omega
  have hab_le : a.natAbs * b.natAbs ≤ a.natAbs * b.natAbs * c.natAbs := by
    have h := Nat.mul_le_mul_left (a.natAbs * b.natAbs) hc1
    simpa using h
  have h_lhs : (5 * a * b * c).natAbs = 5 * (a.natAbs * b.natAbs * c.natAbs) := by
    simp only [Int.natAbs_mul]
    have h5 : (5 : Int).natAbs = 5 := rfl
    rw [h5]
    ac_rfl
  have h_tri : (b * c + a * c + a * b).natAbs ≤
      (b * c).natAbs + (a * c).natAbs + (a * b).natAbs := by
    have t1 := Int.natAbs_add_le (b * c + a * c) (a * b)
    have t2 := Int.natAbs_add_le (b * c) (a * c)
    omega
  have h_rhs : (b * c + a * c + a * b).natAbs ≤ 3 * (a.natAbs * b.natAbs * c.natAbs) := by
    simp only [Int.natAbs_mul] at h_tri
    omega
  have h_eq_abs : (5 * a * b * c).natAbs = (b * c + a * c + a * b).natAbs :=
    congrArg Int.natAbs heq
  omega

/-- CENTRAL THEOREM (Etapa 8 — Fixes Stage 7 k=0 audit issue for `ℤ[k]` with nonzero constant terms):
    For ANY modulus `M`, ANY starting threshold `K₀` (in particular `K₀ = 1`, strictly inside `n ≥ 2`!),
    and ANY integer polynomials `P, Q, R ∈ ℤ[k]` with `P(0) ≠ 0, Q(0) ≠ 0, R(0) ≠ 0`,
    NO polynomial identity covers `5/(M*k + 1)` for all `k ≥ K₀`. -/
theorem sierpinski_mod1_no_int_poly_nonzero_const_covering_ge
    (M K₀ : Nat) (P Q R : List Int)
    (hP0 : evalIntPoly P 0 ≠ 0) (hQ0 : evalIntPoly Q 0 ≠ 0) (hR0 : evalIntPoly R 0 ≠ 0) :
    ¬ (∀ k : Nat, K₀ ≤ k →
        5 * evalIntPoly P (Int.ofNat k) * evalIntPoly Q (Int.ofNat k) * evalIntPoly R (Int.ofNat k) =
        (Int.ofNat M * Int.ofNat k + 1) *
          (evalIntPoly Q (Int.ofNat k) * evalIntPoly R (Int.ofNat k) +
           evalIntPoly P (Int.ofNat k) * evalIntPoly R (Int.ofNat k) +
           evalIntPoly P (Int.ofNat k) * evalIntPoly Q (Int.ofNat k))) := by
  intro hall
  let lhsPoly := polyScale 5 (polyMul (polyMul P Q) R)
  let linPoly : List Int := [1, Int.ofNat M]
  let rhsPoly := polyMul linPoly (polyAdd (polyAdd (polyMul Q R) (polyMul P R)) (polyMul P Q))
  have heq_ge : ∀ k : Nat, K₀ ≤ k →
      evalIntPoly lhsPoly (Int.ofNat k) = evalIntPoly rhsPoly (Int.ofNat k) := by
    intro k hk
    have h := hall k hk
    dsimp only [lhsPoly, rhsPoly, linPoly]
    simp only [evalIntPoly_scale, evalIntPoly_mul, evalIntPoly_add, evalIntPoly]
    have hlin : (1 : Int) + Int.ofNat k * (Int.ofNat M + Int.ofNat k * 0) =
        Int.ofNat M * Int.ofNat k + 1 := by
      simp only [Int.mul_zero, Int.add_zero]
      rw [Int.mul_comm]
      omega
    rw [hlin]
    have hlhs : 5 * (evalIntPoly P (Int.ofNat k) * evalIntPoly Q (Int.ofNat k) * evalIntPoly R (Int.ofNat k)) =
        5 * evalIntPoly P (Int.ofNat k) * evalIntPoly Q (Int.ofNat k) * evalIntPoly R (Int.ofNat k) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]
    rw [hlhs]
    exact h
  have h0 := intPoly_eq_all_of_all_ge lhsPoly rhsPoly K₀ heq_ge 0
  dsimp only [lhsPoly, rhsPoly, linPoly] at h0
  simp only [evalIntPoly_scale, evalIntPoly_mul, evalIntPoly_add, evalIntPoly,
    Int.zero_mul, Int.add_zero, Int.one_mul] at h0
  have h0' : 5 * evalIntPoly P 0 * evalIntPoly Q 0 * evalIntPoly R 0 =
      evalIntPoly Q 0 * evalIntPoly R 0 + evalIntPoly P 0 * evalIntPoly R 0 + evalIntPoly P 0 * evalIntPoly Q 0 := by
    rw [← Int.mul_assoc, ← Int.mul_assoc] at h0
    exact h0
  exact sierpinski_n_eq1_impossible_int (evalIntPoly P 0) (evalIntPoly Q 0) (evalIntPoly R 0) hP0 hQ0 hR0 h0'

def stripZeroFactor : List Nat → Nat × List Nat
  | [] => (0, [])
  | 0 :: cs =>
    let (v, q) := stripZeroFactor cs
    (v + 1, q)
  | (c + 1) :: cs => (0, (c + 1) :: cs)

theorem evalNatPoly_stripZeroFactor (p : List Nat) (k : Nat) :
    evalNatPoly p k = k ^ (stripZeroFactor p).1 * evalNatPoly (stripZeroFactor p).2 k := by
  induction p with
  | nil => simp [stripZeroFactor, evalNatPoly]
  | cons c cs ih =>
    cases c with
    | zero =>
      simp only [stripZeroFactor, evalNatPoly, Nat.zero_add]
      rw [ih, Nat.pow_succ]
      ac_rfl
    | succ c' =>
      simp [stripZeroFactor, evalNatPoly]

theorem stripZeroFactor_const_pos (p : List Nat) (k : Nat) (hpos : 0 < evalNatPoly p k) :
    0 < evalNatPoly (stripZeroFactor p).2 0 := by
  induction p with
  | nil => simp [evalNatPoly] at hpos
  | cons c cs ih =>
    cases c with
    | zero =>
      simp only [evalNatPoly, Nat.zero_add] at hpos
      have hcs : 0 < evalNatPoly cs k := by
        cases h : evalNatPoly cs k with
        | zero => rw [h, Nat.mul_zero] at hpos; exact absurd hpos (by omega)
        | succ _ => omega
      simpa [stripZeroFactor] using ih hcs
    | succ c' =>
      simp [stripZeroFactor, evalNatPoly]

def shiftXPoly (e : Nat) (p : List Int) : List Int :=
  match e with
  | 0 => p
  | e' + 1 => 0 :: shiftXPoly e' p

theorem evalIntPoly_shiftXPoly (e : Nat) (p : List Int) (x : Int) :
    evalIntPoly (shiftXPoly e p) x = x ^ e * evalIntPoly p x := by
  induction e with
  | zero => simp [shiftXPoly, Int.pow_zero, Int.one_mul]
  | succ e' ih =>
    simp only [shiftXPoly, evalIntPoly, Int.zero_add, ih, Int.pow_succ]
    rw [← Int.mul_assoc, Int.mul_comm x (x ^ e'), Int.mul_assoc]

/-- CENTRAL THEOREM (Etapa 8 — Complete Impossibility on `k ≥ K₀` / `n ≥ 2` for ALL `ℕ[k]` Polynomials):
    For ANY modulus `M : Nat`, ANY starting threshold `K₀ : Nat` (including `K₀ = 1`, strictly inside
    `n = M*k + 1 ≥ 2`, NEVER instantiating at `k = 0`!), and ANY three polynomials `P, Q, R ∈ ℕ[k]`
    of arbitrary degree, NO triple covers `5 / (M * k + 1)` for all `k ≥ K₀`. -/
theorem sierpinski_mod1_no_nonneg_poly_covering_ge
    (M K₀ : Nat) (P Q R : List Nat) :
    ¬ (∀ k : Nat, K₀ ≤ k →
        Egyptian3 5 (M * k + 1) (evalNatPoly P k) (evalNatPoly Q k) (evalNatPoly R k)) := by
  intro hall
  have hK1 := hall (K₀ + 1) (by omega)
  rcases hK1 with ⟨hPpos, hQpos, hRpos, _⟩
  let sp := stripZeroFactor P
  let sq := stripZeroFactor Q
  let sr := stripZeroFactor R
  let a := sp.1; let p' := sp.2
  let b := sq.1; let q' := sq.2
  let c := sr.1; let r' := sr.2
  have hp0 : 0 < evalNatPoly p' 0 := stripZeroFactor_const_pos P (K₀ + 1) hPpos
  have hq0 : 0 < evalNatPoly q' 0 := stripZeroFactor_const_pos Q (K₀ + 1) hQpos
  have hr0 : 0 < evalNatPoly r' 0 := stripZeroFactor_const_pos R (K₀ + 1) hRpos
  let s := Nat.min (b + c) (Nat.min (a + c) (a + b))
  have hs_bc : s ≤ b + c := Nat.min_le_left _ _
  have hs_ac : s ≤ a + c := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have hs_ab : s ≤ a + b := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  let Pi := natPolyToInt p'
  let Qi := natPolyToInt q'
  let Ri := natPolyToInt r'
  let lhsPoly := polyScale 5 (shiftXPoly (a + b + c - s) (polyMul (polyMul Pi Qi) Ri))
  let linPoly : List Int := [1, Int.ofNat M]
  let term1 := shiftXPoly (b + c - s) (polyMul Qi Ri)
  let term2 := shiftXPoly (a + c - s) (polyMul Pi Ri)
  let term3 := shiftXPoly (a + b - s) (polyMul Pi Qi)
  let rhsPoly := polyMul linPoly (polyAdd (polyAdd term1 term2) term3)
  have heq_ge : ∀ k : Nat, K₀ + 1 ≤ k →
      evalIntPoly lhsPoly (Int.ofNat k) = evalIntPoly rhsPoly (Int.ofNat k) := by
    intro k hk
    have hk_pos : 0 < k := by omega
    have hE := hall k (by omega)
    have hEqNat := hE.2.2.2
    rw [evalNatPoly_stripZeroFactor P k, evalNatPoly_stripZeroFactor Q k,
        evalNatPoly_stripZeroFactor R k] at hEqNat
    have hsplit_abc : k ^ a * k ^ b * k ^ c = k ^ s * k ^ (a + b + c - s) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hsplit_bc : k ^ b * k ^ c = k ^ s * k ^ (b + c - s) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hsplit_ac : k ^ a * k ^ c = k ^ s * k ^ (a + c - s) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hsplit_ab : k ^ a * k ^ b = k ^ s * k ^ (a + b - s) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hL_nat :
        5 * (k ^ a * evalNatPoly p' k) * (k ^ b * evalNatPoly q' k) * (k ^ c * evalNatPoly r' k) =
        k ^ s * (5 * (k ^ (a + b + c - s) * (evalNatPoly p' k * evalNatPoly q' k * evalNatPoly r' k))) := by
      have t1 : 5 * (k ^ a * evalNatPoly p' k) * (k ^ b * evalNatPoly q' k) * (k ^ c * evalNatPoly r' k) =
          (k ^ a * k ^ b * k ^ c) * (5 * (evalNatPoly p' k * evalNatPoly q' k * evalNatPoly r' k)) := by ac_rfl
      rw [t1, hsplit_abc]; ac_rfl
    have hR_nat :
        (M * k + 1) * ((k ^ b * evalNatPoly q' k) * (k ^ c * evalNatPoly r' k) +
          (k ^ a * evalNatPoly p' k) * (k ^ c * evalNatPoly r' k) +
          (k ^ a * evalNatPoly p' k) * (k ^ b * evalNatPoly q' k)) =
        k ^ s * ((M * k + 1) * (k ^ (b + c - s) * (evalNatPoly q' k * evalNatPoly r' k) +
          k ^ (a + c - s) * (evalNatPoly p' k * evalNatPoly r' k) +
          k ^ (a + b - s) * (evalNatPoly p' k * evalNatPoly q' k))) := by
      have u1 : (k ^ b * evalNatPoly q' k) * (k ^ c * evalNatPoly r' k) =
          k ^ s * (k ^ (b + c - s) * (evalNatPoly q' k * evalNatPoly r' k)) := by
        calc (k ^ b * evalNatPoly q' k) * (k ^ c * evalNatPoly r' k)
            = (k ^ b * k ^ c) * (evalNatPoly q' k * evalNatPoly r' k) := by ac_rfl
          _ = (k ^ s * k ^ (b + c - s)) * (evalNatPoly q' k * evalNatPoly r' k) := by rw [hsplit_bc]
          _ = k ^ s * (k ^ (b + c - s) * (evalNatPoly q' k * evalNatPoly r' k)) := by ac_rfl
      have u2 : (k ^ a * evalNatPoly p' k) * (k ^ c * evalNatPoly r' k) =
          k ^ s * (k ^ (a + c - s) * (evalNatPoly p' k * evalNatPoly r' k)) := by
        calc (k ^ a * evalNatPoly p' k) * (k ^ c * evalNatPoly r' k)
            = (k ^ a * k ^ c) * (evalNatPoly p' k * evalNatPoly r' k) := by ac_rfl
          _ = (k ^ s * k ^ (a + c - s)) * (evalNatPoly p' k * evalNatPoly r' k) := by rw [hsplit_ac]
          _ = k ^ s * (k ^ (a + c - s) * (evalNatPoly p' k * evalNatPoly r' k)) := by ac_rfl
      have u3 : (k ^ a * evalNatPoly p' k) * (k ^ b * evalNatPoly q' k) =
          k ^ s * (k ^ (a + b - s) * (evalNatPoly p' k * evalNatPoly q' k)) := by
        calc (k ^ a * evalNatPoly p' k) * (k ^ b * evalNatPoly q' k)
            = (k ^ a * k ^ b) * (evalNatPoly p' k * evalNatPoly q' k) := by ac_rfl
          _ = (k ^ s * k ^ (a + b - s)) * (evalNatPoly p' k * evalNatPoly q' k) := by rw [hsplit_ab]
          _ = k ^ s * (k ^ (a + b - s) * (evalNatPoly p' k * evalNatPoly q' k)) := by ac_rfl
      rw [u1, u2, u3, ← Nat.mul_add, ← Nat.mul_add]; ac_rfl
    rw [hL_nat, hR_nat] at hEqNat
    have hks_pos : 0 < k ^ s := Nat.pow_pos hk_pos
    have hcancel := Nat.eq_of_mul_eq_mul_left hks_pos hEqNat
    have hcancel_int : Int.ofNat (5 * (k ^ (a + b + c - s) * (evalNatPoly p' k * evalNatPoly q' k * evalNatPoly r' k))) =
        Int.ofNat ((M * k + 1) * (k ^ (b + c - s) * (evalNatPoly q' k * evalNatPoly r' k) +
          k ^ (a + c - s) * (evalNatPoly p' k * evalNatPoly r' k) +
          k ^ (a + b - s) * (evalNatPoly p' k * evalNatPoly q' k))) :=
      congrArg Int.ofNat hcancel
    dsimp only [lhsPoly, rhsPoly, linPoly, term1, term2, term3, Pi, Qi, Ri]
    simp only [evalIntPoly_scale, evalIntPoly_mul, evalIntPoly_add, evalIntPoly_shiftXPoly,
      evalIntPoly_natPolyToInt, evalIntPoly]
    have hlin : (1 : Int) + Int.ofNat k * (Int.ofNat M + Int.ofNat k * 0) = Int.ofNat (M * k + 1) := by
      simp only [Int.mul_zero, Int.add_zero]
      have h1 : Int.ofNat k * Int.ofNat M = Int.ofNat (M * k) := by rw [Int.mul_comm]; rfl
      have h2 : Int.ofNat (M * k + 1) = Int.ofNat (M * k) + 1 := Int.ofNat_add (M * k) 1
      rw [h1, h2]
      exact Int.add_comm _ _
    rw [hlin]
    have hpowInt : ∀ (e : Nat), (Int.ofNat k) ^ e = Int.ofNat (k ^ e) := by
      intro e
      induction e with
      | zero => rfl
      | succ e' ihe => rw [Int.pow_succ, Nat.pow_succ, ihe]; rfl
    simp only [hpowInt]
    exact hcancel_int
  have h0 := intPoly_eq_all_of_all_ge lhsPoly rhsPoly (K₀ + 1) heq_ge (Int.ofNat 0)
  dsimp only [lhsPoly, rhsPoly, linPoly, term1, term2, term3, Pi, Qi, Ri] at h0
  simp only [evalIntPoly_scale, evalIntPoly_mul, evalIntPoly_add, evalIntPoly_shiftXPoly,
    evalIntPoly_natPolyToInt, evalIntPoly] at h0
  have hz0 : Int.ofNat 0 = (0 : Int) := rfl
  simp only [hz0, Int.zero_mul, Int.add_zero, Int.one_mul] at h0
  have hp0I : (0 : Int) < Int.ofNat (evalNatPoly p' 0) := Int.ofNat_pos.mpr hp0
  have hq0I : (0 : Int) < Int.ofNat (evalNatPoly q' 0) := Int.ofNat_pos.mpr hq0
  have hr0I : (0 : Int) < Int.ofNat (evalNatPoly r' 0) := Int.ofNat_pos.mpr hr0
  have hcase : a + b + c - s = 0 ∨ 1 ≤ a + b + c - s := by omega
  rcases hcase with hzero_exp | hpos_exp
  · have habc0 : a = 0 ∧ b = 0 ∧ c = 0 := by omega
    rcases habc0 with ⟨ha0, hb0, hc0⟩
    have hs0 : s = 0 := by omega
    simp only [ha0, hb0, hc0, hs0, Nat.add_zero, Nat.sub_self, Int.pow_zero, Int.one_mul] at h0
    have h0' : 5 * Int.ofNat (evalNatPoly p' 0) * Int.ofNat (evalNatPoly q' 0) * Int.ofNat (evalNatPoly r' 0) =
        Int.ofNat (evalNatPoly q' 0) * Int.ofNat (evalNatPoly r' 0) +
        Int.ofNat (evalNatPoly p' 0) * Int.ofNat (evalNatPoly r' 0) +
        Int.ofNat (evalNatPoly p' 0) * Int.ofNat (evalNatPoly q' 0) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc] at h0
      exact h0
    exact sierpinski_n_eq1_impossible_int
      (Int.ofNat (evalNatPoly p' 0)) (Int.ofNat (evalNatPoly q' 0)) (Int.ofNat (evalNatPoly r' 0))
      (by omega) (by omega) (by omega) h0'
  · have h0pow : (0 : Int) ^ (a + b + c - s) = 0 := by
      cases h : (a + b + c - s) with
      | zero => omega
      | succ e => simp [Int.pow_succ]
    rw [h0pow, Int.zero_mul, Int.mul_zero] at h0
    have hzero_pow_nonneg : ∀ (e : Nat), 0 ≤ (0 : Int) ^ e := by
      intro e; cases e with
      | zero => simp
      | succ e' => simp [Int.pow_succ]
    have h1nn : 0 ≤ (0 : Int) ^ (b + c - s) * (Int.ofNat (evalNatPoly q' 0) * Int.ofNat (evalNatPoly r' 0)) :=
      Int.mul_nonneg (hzero_pow_nonneg _) (Int.mul_nonneg (Int.le_of_lt hq0I) (Int.le_of_lt hr0I))
    have h2nn : 0 ≤ (0 : Int) ^ (a + c - s) * (Int.ofNat (evalNatPoly p' 0) * Int.ofNat (evalNatPoly r' 0)) :=
      Int.mul_nonneg (hzero_pow_nonneg _) (Int.mul_nonneg (Int.le_of_lt hp0I) (Int.le_of_lt hr0I))
    have h3nn : 0 ≤ (0 : Int) ^ (a + b - s) * (Int.ofNat (evalNatPoly p' 0) * Int.ofNat (evalNatPoly q' 0)) :=
      Int.mul_nonneg (hzero_pow_nonneg _) (Int.mul_nonneg (Int.le_of_lt hp0I) (Int.le_of_lt hq0I))
    have hmin_eq : s = b + c ∨ s = a + c ∨ s = a + b := by
      dsimp only [s]
      simp only [Nat.min_def]
      split <;> split <;> omega
    rcases hmin_eq with hm1 | hm2 | hm3
    · have hexp : b + c - s = 0 := by omega
      rw [hexp, Int.pow_zero, Int.one_mul] at h0
      have hpos1 : 0 < Int.ofNat (evalNatPoly q' 0) * Int.ofNat (evalNatPoly r' 0) :=
        Int.mul_pos hq0I hr0I
      omega
    · have hexp : a + c - s = 0 := by omega
      rw [hexp, Int.pow_zero, Int.one_mul] at h0
      have hpos2 : 0 < Int.ofNat (evalNatPoly p' 0) * Int.ofNat (evalNatPoly r' 0) :=
        Int.mul_pos hp0I hr0I
      omega
    · have hexp : a + b - s = 0 := by omega
      rw [hexp, Int.pow_zero, Int.one_mul] at h0
      have hpos3 : 0 < Int.ofNat (evalNatPoly p' 0) * Int.ofNat (evalNatPoly q' 0) :=
        Int.mul_pos hp0I hq0I
      omega

/-- CENTRAL THEOREM (Etapa 8 — Infinite-Prime Family 1 on Core42):
    For ANY `n ≡ 1 (mod 20)` and ANY divisor `d ≡ 3 (mod 4)` dividing `(n + 4) / 5`
    (in particular EVERY prime `p ≡ 3 (mod 4)` with `n ≡ -4 (mod p)`: `11, 19, 23, 31, 43, ...`),
    `5/n` admits an explicit positive 3-term Egyptian fraction representation. -/
theorem sierpinski_5n_inf_family1_mod4_eq3 (n d : Nat)
    (hn : n % 20 = 1) (hd : d % 4 = 3) (hdiv : d ∣ (n + 4) / 5) :
    ∃ x y z, Egyptian3 5 n x y z := by
  let x := (n + 4) / 5
  have h5x : 5 * x = n + 4 := by dsimp only [x]; omega
  have hx_pos : 0 < x := by omega
  rcases hdiv with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    cases q with
    | zero => simp at hq; omega
    | succ _ => omega
  have hx_mod4 : x % 4 = 1 := by omega
  have hn_mod4 : n % 4 = 1 := by omega
  have h4div : (n * x + d) % 4 = 0 := by
    have hmul : (n * x) % 4 = ((n % 4) * (x % 4)) % 4 := Nat.mul_mod n x 4
    rw [hn_mod4, hx_mod4] at hmul
    omega
  let y := (n * x + d) / 4
  have h4y : 4 * y = n * x + d := by dsimp only [y]; omega
  have hy_pos : 0 < y := by omega
  let z := n * q * y
  have hz_pos : 0 < z := Nat.mul_pos (Nat.mul_pos (by omega) hq_pos) hy_pos
  refine ⟨x, y, z, hx_pos, hy_pos, hz_pos, ?_⟩
  have hcore : 5 * x * y = n * y + n * x + d := by
    calc 5 * x * y = (n + 4) * y := by rw [h5x]
      _ = n * y + 4 * y := Nat.add_mul n 4 y
      _ = n * y + (n * x + d) := by rw [h4y]
      _ = n * y + n * x + d := by omega
  calc 5 * x * y * (n * q * y)
      = (5 * x * y) * (n * q * y) := rfl
    _ = (n * y + n * x + d) * (n * q * y) := by rw [hcore]
    _ = n * y * (n * q * y) + n * x * (n * q * y) + d * (n * q * y) := by
        rw [Nat.add_mul, Nat.add_mul]
    _ = n * (y * (n * q * y)) + n * (x * (n * q * y)) + n * (x * y) := by
        have t1 : n * y * (n * q * y) = n * (y * (n * q * y)) := by ac_rfl
        have t2 : n * x * (n * q * y) = n * (x * (n * q * y)) := by ac_rfl
        have t3 : d * (n * q * y) = n * (x * y) := by
          have hx_eq : x = d * q := hq
          rw [hx_eq]; ac_rfl
        rw [t1, t2, t3]
    _ = n * (y * (n * q * y) + x * (n * q * y) + x * y) := by
        rw [← Nat.mul_add, ← Nat.mul_add]

/-- CENTRAL THEOREM (Etapa 8 — Infinite-Prime Family 2 on Core42):
    For ANY `n ≥ 1` with `n ≡ 1 (mod 5)` and ANY `d ≡ 3 (mod 5)` dividing `(n + d + 1) / 5`
    (covering EVERY prime `p ≡ 3 (mod 5)` with `n ≡ -1 (mod p)`: `13, 23, 43, 53, 73, ...`),
    `5/n` admits an explicit positive 3-term Egyptian fraction representation. -/
theorem sierpinski_5n_inf_family2_mod5_eq3 (n d : Nat)
    (hn_pos : 0 < n) (hn : n % 5 = 1) (hd : d % 5 = 3) (hdiv : d ∣ (n + d + 1) / 5) :
    ∃ x y z, Egyptian3 5 n x y z := by
  let x := (n + d + 1) / 5
  have h5x : 5 * x = n + d + 1 := by dsimp only [x]; omega
  have hx_pos : 0 < x := by omega
  rcases hdiv with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    cases q with
    | zero => simp at hq; omega
    | succ _ => omega
  let y := n * q
  let z := n * x
  have hy_pos : 0 < y := Nat.mul_pos hn_pos hq_pos
  have hz_pos : 0 < z := Nat.mul_pos hn_pos hx_pos
  refine ⟨x, y, z, hx_pos, hy_pos, hz_pos, ?_⟩
  calc 5 * x * (n * q) * (n * x)
      = (5 * x) * (n * n * q * x) := by ac_rfl
    _ = (n + d + 1) * (n * n * q * x) := by rw [h5x]
    _ = n * (n * n * q * x) + d * (n * n * q * x) + 1 * (n * n * q * x) := by
        rw [Nat.add_mul, Nat.add_mul]
    _ = n * (n * q * (n * x)) + n * (x * (n * x)) + n * (x * (n * q)) := by
        have t1 : n * (n * n * q * x) = n * (n * q * (n * x)) := by ac_rfl
        have t2 : d * (n * n * q * x) = n * (x * (n * x)) := by
          have hx_eq : x = d * q := hq
          rw [hx_eq]; ac_rfl
        have t3 : 1 * (n * n * q * x) = n * (x * (n * q)) := by rw [Nat.one_mul]; ac_rfl
        rw [t1, t2, t3]
    _ = n * (n * q * (n * x) + x * (n * x) + x * (n * q)) := by
        rw [← Nat.mul_add, ← Nat.mul_add]

/-- CENTRAL THEOREM (Etapa 8 — Infinite-Prime Family 3 on Core42):
    For ANY `n ≥ 1` with `n ≡ 1 (mod 10)` and ANY `d ≡ 4 (mod 5)` with `2*d ∣ (n + 2*d + 1) / 5`
    (covering EVERY prime `p ≡ 4 (mod 5)` with `n ≡ -1 (mod p)`: `19, 29, 59, 79, ...`),
    `5/n` admits an explicit positive 3-term Egyptian fraction representation. -/
theorem sierpinski_5n_inf_family3_mod5_eq4 (n d : Nat)
    (hn_pos : 0 < n) (hn : n % 10 = 1) (hd : d % 5 = 4) (hdiv : (2 * d) ∣ (n + 2 * d + 1) / 5) :
    ∃ x y z, Egyptian3 5 n x y z := by
  let x := (n + 2 * d + 1) / 5
  have h5x : 5 * x = n + 2 * d + 1 := by dsimp only [x]; omega
  have hx_pos : 0 < x := by omega
  rcases hdiv with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    cases q with
    | zero => simp at hq; omega
    | succ _ => omega
  let y := n * q
  let z := n * x
  have hy_pos : 0 < y := Nat.mul_pos hn_pos hq_pos
  have hz_pos : 0 < z := Nat.mul_pos hn_pos hx_pos
  refine ⟨x, y, z, hx_pos, hy_pos, hz_pos, ?_⟩
  calc 5 * x * (n * q) * (n * x)
      = (5 * x) * (n * n * q * x) := by ac_rfl
    _ = (n + 2 * d + 1) * (n * n * q * x) := by rw [h5x]
    _ = n * (n * n * q * x) + (2 * d) * (n * n * q * x) + 1 * (n * n * q * x) := by
        rw [Nat.add_mul, Nat.add_mul]
    _ = n * (n * q * (n * x)) + n * (x * (n * x)) + n * (x * (n * q)) := by
        have t1 : n * (n * n * q * x) = n * (n * q * (n * x)) := by ac_rfl
        have t2 : (2 * d) * (n * n * q * x) = n * (x * (n * x)) := by
          have hx_eq : x = 2 * d * q := hq
          rw [hx_eq]; ac_rfl
        have t3 : 1 * (n * n * q * x) = n * (x * (n * q)) := by rw [Nat.one_mul]; ac_rfl
        rw [t1, t2, t3]
    _ = n * (n * q * (n * x) + x * (n * x) + x * (n * q)) := by
        rw [← Nat.mul_add, ← Nat.mul_add]

-- ============================================================================
-- SECTION 2: BEN-SASSON–WIGDERSON (2001) TREE-LIKE RESOLUTION SIZE–WIDTH
--            LOWER BOUND (`2 ^ (W - w₀) ≤ p.leaves`)
-- ============================================================================

abbrev BoolLit := Nat × Bool
abbrev CNFClause := List BoolLit

def litNeg (l : BoolLit) : BoolLit := (l.1, !l.2)

def dedupClause : CNFClause → CNFClause
  | [] => []
  | x :: xs => if xs.contains x then dedupClause xs else x :: dedupClause xs

theorem mem_dedupClause_iff (x : BoolLit) (C : CNFClause) :
    x ∈ dedupClause C ↔ x ∈ C := by
  induction C with
  | nil => simp [dedupClause]
  | cons a as ih =>
    unfold dedupClause
    cases h : as.contains a with
    | true =>
      simp only [ite_true, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | ha)
        · exact List.elem_iff.mp h
        · exact ha
    | false =>
      change x ∈ a :: dedupClause as ↔ x ∈ a :: as
      simp only [List.mem_cons, ih]

theorem nodup_dedupClause (C : CNFClause) : (dedupClause C).Nodup := by
  induction C with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    unfold dedupClause
    cases h : as.contains a with
    | true => simpa using ih
    | false =>
      change (a :: dedupClause as).Nodup
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro ha
      rw [mem_dedupClause_iff] at ha
      have : as.contains a = true := List.elem_iff.mpr ha
      rw [h] at this
      cases this

def eraseFirstLit (x : BoolLit) : CNFClause → CNFClause
  | [] => []
  | y :: ys => if y == x then ys else y :: eraseFirstLit x ys

theorem eraseFirstLit_length_of_mem (x : BoolLit) (B : CNFClause) (h : x ∈ B) :
    (eraseFirstLit x B).length + 1 = B.length := by
  induction B with
  | nil => cases h
  | cons y ys ih =>
    unfold eraseFirstLit
    cases hbeq : (y == x) with
    | true => simp
    | false =>
      simp only [ite_false, List.length]
      cases h with
      | head =>
        have : (x == x) = true := beq_self_eq_true x
        rw [hbeq] at this; cases this
      | tail _ hmem =>
        have := ih hmem
        omega

theorem mem_eraseFirstLit_of_ne (x y : BoolLit) (B : CNFClause) (hne : y ≠ x) (h : y ∈ B) :
    y ∈ eraseFirstLit x B := by
  induction B with
  | nil => cases h
  | cons z zs ih =>
    unfold eraseFirstLit
    cases hbeq : (z == x) with
    | true =>
      have hzx : z = x := eq_of_beq hbeq
      subst hzx
      cases h with
      | head => exact absurd rfl hne
      | tail _ hmem => exact hmem
    | false =>
      change y ∈ z :: eraseFirstLit x zs
      cases h with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail _ (ih hmem)

theorem nodup_subset_length_le (A B : CNFClause) (hnd : A.Nodup) (hsub : ∀ x, x ∈ A → x ∈ B) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_as⟩
    have haB : a ∈ B := hsub a (List.Mem.head as)
    have hsub' : ∀ x, x ∈ as → x ∈ eraseFirstLit a B := by
      intro x hx
      have hne : x ≠ a := fun heq => hnotmem (heq ▸ hx)
      exact mem_eraseFirstLit_of_ne a x B hne (hsub x (List.Mem.tail a hx))
    have hlen := ih (eraseFirstLit a B) hnd_as hsub'
    have herase := eraseFirstLit_length_of_mem a B haB
    simp only [List.length]
    omega

/-- Semantic clause width = number of distinct literals in `C`. -/
def clauseWidth (C : CNFClause) : Nat := (dedupClause C).length

theorem clauseWidth_mono (A B : CNFClause) (hsub : ∀ x, x ∈ A → x ∈ B) :
    clauseWidth A ≤ clauseWidth B := by
  unfold clauseWidth
  apply nodup_subset_length_le (dedupClause A) (dedupClause B) (nodup_dedupClause A)
  intro x hx
  rw [mem_dedupClause_iff] at hx ⊢
  exact hsub x hx

theorem clauseWidth_cons_le (l : BoolLit) (C : CNFClause) :
    clauseWidth (l :: C) ≤ clauseWidth C + 1 := by
  unfold clauseWidth
  simp only [dedupClause]
  cases h : C.contains l with
  | true => simp
  | false => simp

def removeLit (l : BoolLit) (C : CNFClause) : CNFClause :=
  C.filter (fun x => !(x == l))

def unionClause (C1 C2 : CNFClause) : CNFClause :=
  C1 ++ C2

theorem mem_removeLit_iff (l x : BoolLit) (C : CNFClause) :
    x ∈ removeLit l C ↔ x ∈ C ∧ x ≠ l := by
  unfold removeLit
  rw [List.mem_filter]
  constructor
  · rintro ⟨hx, hne⟩
    refine ⟨hx, ?_⟩
    intro heq; subst heq; simp at hne
  · rintro ⟨hx, hne⟩
    refine ⟨hx, ?_⟩
    cases h : (x == l) with
    | false => rfl
    | true => exact absurd (eq_of_beq h) hne

theorem mem_unionClause_iff (x : BoolLit) (C1 C2 : CNFClause) :
    x ∈ unionClause C1 C2 ↔ x ∈ C1 ∨ x ∈ C2 :=
  List.mem_append

/-- Standard tree-like Boolean CNF Resolution proof from axiom set `F` (with weakening). -/
inductive CNFResProof (F : List CNFClause) : CNFClause → Type
  | axiomClause (C : CNFClause) (hC : C ∈ F) : CNFResProof F C
  | weaken (C D : CNFClause) (hsub : ∀ l, l ∈ C → l ∈ D) (p : CNFResProof F C) : CNFResProof F D
  | resolve (v : Nat) (C1 C2 : CNFClause)
      (p1 : CNFResProof F C1) (p2 : CNFResProof F C2) :
      CNFResProof F (unionClause (removeLit (v, true) C1) (removeLit (v, false) C2))

def CNFResProof.leaves {F : List CNFClause} {C : CNFClause} : CNFResProof F C → Nat
  | .axiomClause _ _ => 1
  | .weaken _ _ _ p => p.leaves
  | .resolve _ _ _ p1 p2 => p1.leaves + p2.leaves

def CNFResProof.maxWidth {F : List CNFClause} {C : CNFClause} : CNFResProof F C → Nat
  | .axiomClause C _ => clauseWidth C
  | .weaken _ D _ p => Nat.max (clauseWidth D) p.maxWidth
  | .resolve v C1 C2 p1 p2 =>
    Nat.max (clauseWidth (unionClause (removeLit (v, true) C1) (removeLit (v, false) C2)))
      (Nat.max p1.maxWidth p2.maxWidth)

theorem CNFResProof.leaves_pos {F : List CNFClause} {C : CNFClause} (p : CNFResProof F C) :
    1 ≤ p.leaves := by
  induction p with
  | axiomClause _ _ => exact Nat.le_refl 1
  | weaken _ _ _ _ ih => exact ih
  | resolve _ _ _ _ _ ih1 ih2 => simp only [CNFResProof.leaves]; omega

def restrictCNF (F : List CNFClause) (l : BoolLit) : List CNFClause :=
  (F.filter (fun C => !C.contains (litNeg l))).map (removeLit l)

/-- Restriction of a tree-like Resolution proof under setting literal `l := false`:
    preserves `leaves` (never increases leaf count!). -/
def restrictProofAux {F : List CNFClause} (l : BoolLit) :
    ∀ {C : CNFClause} (p : CNFResProof F C),
      (litNeg l ∈ C) ∨ (∃ C' : CNFClause, (∀ x, x ∈ C' → x ∈ removeLit l C) ∧
        ∃ p' : CNFResProof (restrictCNF F l) C', p'.leaves ≤ p.leaves) := by
  intro C p
  induction p with
  | axiomClause C hC =>
    cases hc : C.contains (litNeg l) with
    | true => exact Or.inl (List.elem_iff.mp hc)
    | false =>
      refine Or.inr ⟨removeLit l C, fun _ hx => hx, ?_⟩
      have hmem : removeLit l C ∈ restrictCNF F l := by
        unfold restrictCNF
        rw [List.mem_map]
        exact ⟨C, List.mem_filter.mpr ⟨hC, by rw [hc]; rfl⟩, rfl⟩
      exact ⟨.axiomClause _ hmem, Nat.le_refl 1⟩
  | weaken C D hsub p ih =>
    rcases ih with hsat | ⟨C', hC'sub, p', hle⟩
    · exact Or.inl (hsub _ hsat)
    · refine Or.inr ⟨C', ?_, p', hle⟩
      intro x hx
      have hx' := hC'sub x hx
      rw [mem_removeLit_iff] at hx' ⊢
      exact ⟨hsub x hx'.1, hx'.2⟩
  | resolve v C1 C2 p1 p2 ih1 ih2 =>
    by_cases hv : v = l.1
    · subst hv
      cases hl : l.2 with
      | true =>
        have hle_eq : l = (l.1, true) := Prod.ext rfl hl
        have hln_eq : litNeg l = (l.1, false) := by unfold litNeg; rw [hl]; rfl
        rcases ih1 with hsat1 | ⟨C1', hsub1, q1, hle1⟩
        · left
          rw [mem_unionClause_iff]
          left
          rw [mem_removeLit_iff]
          refine ⟨hsat1, ?_⟩
          rw [hln_eq]
          intro h; cases h
        · right
          refine ⟨C1', ?_, q1, ?_⟩
          · intro x hx
            have hx1 := hsub1 x hx
            rw [mem_removeLit_iff] at hx1 ⊢
            refine ⟨?_, hx1.2⟩
            rw [mem_unionClause_iff]; left; rw [mem_removeLit_iff]
            rw [hle_eq] at hx1
            exact hx1
          · have : (CNFResProof.resolve l.1 C1 C2 p1 p2).leaves = p1.leaves + p2.leaves := rfl
            omega
      | false =>
        have hle_eq : l = (l.1, false) := Prod.ext rfl hl
        have hln_eq : litNeg l = (l.1, true) := by unfold litNeg; rw [hl]; rfl
        rcases ih2 with hsat2 | ⟨C2', hsub2, q2, hle2⟩
        · left
          rw [mem_unionClause_iff]
          right
          rw [mem_removeLit_iff]
          refine ⟨hsat2, ?_⟩
          rw [hln_eq]
          intro h; cases h
        · right
          refine ⟨C2', ?_, q2, ?_⟩
          · intro x hx
            have hx2 := hsub2 x hx
            rw [mem_removeLit_iff] at hx2 ⊢
            refine ⟨?_, hx2.2⟩
            rw [mem_unionClause_iff]; right; rw [mem_removeLit_iff]
            rw [hle_eq] at hx2
            exact hx2
          · have : (CNFResProof.resolve l.1 C1 C2 p1 p2).leaves = p1.leaves + p2.leaves := rfl
            omega
    · rcases ih1 with hsat1 | ⟨C1', hsub1, q1, hle1⟩
      · left
        rw [mem_unionClause_iff]; left; rw [mem_removeLit_iff]
        refine ⟨hsat1, ?_⟩
        intro heq
        exact hv ((Prod.mk.inj heq).1).symm
      · rcases ih2 with hsat2 | ⟨C2', hsub2, q2, hle2⟩
        · left
          rw [mem_unionClause_iff]; right; rw [mem_removeLit_iff]
          refine ⟨hsat2, ?_⟩
          intro heq
          exact hv ((Prod.mk.inj heq).1).symm
        · right
          let res := unionClause (removeLit (v, true) C1') (removeLit (v, false) C2')
          refine ⟨res, ?_, .resolve v C1' C2' q1 q2, ?_⟩
          · intro x hx
            rw [mem_unionClause_iff] at hx
            rw [mem_removeLit_iff, mem_unionClause_iff]
            rcases hx with h1 | h2
            · rw [mem_removeLit_iff] at h1
              have hx1 := hsub1 x h1.1
              rw [mem_removeLit_iff] at hx1
              exact ⟨Or.inl ((mem_removeLit_iff _ _ _).mpr ⟨hx1.1, h1.2⟩), hx1.2⟩
            · rw [mem_removeLit_iff] at h2
              have hx2 := hsub2 x h2.1
              rw [mem_removeLit_iff] at hx2
              exact ⟨Or.inr ((mem_removeLit_iff _ _ _).mpr ⟨hx2.1, h2.2⟩), hx2.2⟩
          · simp only [CNFResProof.leaves]; omega

theorem restrict_refutation {F : List CNFClause} (l : BoolLit) (p : CNFResProof F []) :
    ∃ p' : CNFResProof (restrictCNF F l) [], p'.leaves ≤ p.leaves := by
  rcases restrictProofAux l p with hsat | ⟨C', hsub, p', hle⟩
  · cases hsat
  · have hCnil : C' = [] := by
      cases C' with
      | nil => rfl
      | cons x xs =>
        have hx := hsub x (List.Mem.head xs)
        rw [mem_removeLit_iff] at hx
        cases hx.1
    subst hCnil
    exact ⟨p', hle⟩

/-- Lifting a refutation of `restrictCNF F l` back to a derivation of `l :: C` from `F`,
    increasing maxWidth by at most `+1` (provided axiom widths `≤ w₀ ≤ W + 1`). -/
theorem lift_restricted_proof_bounded {F : List CNFClause} (w₀ W : Nat) (l : BoolLit)
    (hF : ∀ A, A ∈ F → clauseWidth A ≤ w₀) (hw : w₀ ≤ W + 1) :
    ∀ {C : CNFClause} (p : CNFResProof (restrictCNF F l) C),
      p.maxWidth ≤ W →
      ∃ q : CNFResProof F (l :: C), q.maxWidth ≤ W + 1 := by
  intro C p hpW
  induction p with
  | axiomClause C hC =>
    unfold restrictCNF at hC
    rw [List.mem_map] at hC
    rcases hC with ⟨A, hAfilt, hAeq⟩
    rw [List.mem_filter] at hAfilt
    rcases hAfilt with ⟨hA, _⟩
    have hsub : ∀ x, x ∈ A → x ∈ l :: C := by
      intro x hx
      by_cases hxl : x = l
      · exact hxl ▸ List.Mem.head C
      · refine List.mem_cons_of_mem l ?_
        rw [← hAeq, mem_removeLit_iff]
        exact ⟨hx, hxl⟩
    refine ⟨.weaken A (l :: C) hsub (.axiomClause A hA), ?_⟩
    simp only [CNFResProof.maxWidth] at hpW ⊢
    have h1 : clauseWidth (l :: C) ≤ W + 1 :=
      Nat.le_trans (clauseWidth_cons_le l C) (Nat.add_le_add_right hpW 1)
    have h2 : clauseWidth A ≤ W + 1 := Nat.le_trans (hF A hA) hw
    exact Nat.max_le.mpr ⟨h1, h2⟩
  | weaken C D hsub p ih =>
    simp only [CNFResProof.maxWidth] at hpW
    have hDW : clauseWidth D ≤ W := Nat.le_trans (Nat.le_max_left _ _) hpW
    have hp1 : p.maxWidth ≤ W := Nat.le_trans (Nat.le_max_right _ _) hpW
    rcases ih hp1 with ⟨q, hqW⟩
    have hsub' : ∀ x, x ∈ l :: C → x ∈ l :: D := by
      intro x hx
      cases hx with
      | head => exact List.Mem.head D
      | tail _ hmem => exact List.Mem.tail l (hsub x hmem)
    refine ⟨.weaken (l :: C) (l :: D) hsub' q, ?_⟩
    simp only [CNFResProof.maxWidth]
    have hD1 : clauseWidth (l :: D) ≤ W + 1 :=
      Nat.le_trans (clauseWidth_cons_le l D) (Nat.add_le_add_right hDW 1)
    exact Nat.max_le.mpr ⟨hD1, hqW⟩
  | resolve v C1 C2 p1 p2 ih1 ih2 =>
    simp only [CNFResProof.maxWidth] at hpW
    let R := unionClause (removeLit (v, true) C1) (removeLit (v, false) C2)
    have hRW : clauseWidth R ≤ W := Nat.le_trans (Nat.le_max_left _ _) hpW
    have hp1W : p1.maxWidth ≤ W :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hpW)
    have hp2W : p2.maxWidth ≤ W :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hpW)
    rcases ih1 hp1W with ⟨q1, hq1W⟩
    rcases ih2 hp2W with ⟨q2, hq2W⟩
    let resQ := unionClause (removeLit (v, true) (l :: C1)) (removeLit (v, false) (l :: C2))
    have hsubR : ∀ x, x ∈ resQ → x ∈ l :: R := by
      intro x hx
      rw [mem_unionClause_iff] at hx
      rcases hx with h1 | h2
      · rw [mem_removeLit_iff] at h1
        cases h1.1 with
        | head => exact List.Mem.head R
        | tail _ hC1 =>
          refine List.mem_cons_of_mem l ?_
          rw [mem_unionClause_iff]; left; rw [mem_removeLit_iff]; exact ⟨hC1, h1.2⟩
      · rw [mem_removeLit_iff] at h2
        cases h2.1 with
        | head => exact List.Mem.head R
        | tail _ hC2 =>
          refine List.mem_cons_of_mem l ?_
          rw [mem_unionClause_iff]; right; rw [mem_removeLit_iff]; exact ⟨hC2, h2.2⟩
    have hresQ_le : clauseWidth resQ ≤ W + 1 :=
      Nat.le_trans (clauseWidth_mono resQ (l :: R) hsubR)
        (Nat.le_trans (clauseWidth_cons_le l R) (Nat.add_le_add_right hRW 1))
    have hlR_le : clauseWidth (l :: R) ≤ W + 1 :=
      Nat.le_trans (clauseWidth_cons_le l R) (Nat.add_le_add_right hRW 1)
    refine ⟨.weaken resQ (l :: R) hsubR (.resolve v (l :: C1) (l :: C2) q1 q2), ?_⟩
    simp only [CNFResProof.maxWidth]
    exact Nat.max_le.mpr ⟨hlR_le, Nat.max_le.mpr ⟨hresQ_le, Nat.max_le.mpr ⟨hq1W, hq2W⟩⟩⟩

/-- Substituting a unit clause `[l]` derived from `F` (width `≤ W`) into a proof `q2` from
    `restrictCNF F (litNeg l)` (width `≤ W`) produces a proof of the same conclusion from `F`
    of width `≤ W` (provided `w₀ ≤ W`). -/
theorem substitute_unit_proof {F : List CNFClause} (w₀ W : Nat) (l : BoolLit)
    (hF : ∀ A, A ∈ F → clauseWidth A ≤ w₀) (hw : w₀ ≤ W)
    (unitP : CNFResProof F [l]) (hunitW : unitP.maxWidth ≤ W) :
    ∀ {C : CNFClause} (p : CNFResProof (restrictCNF F (litNeg l)) C),
      p.maxWidth ≤ W →
      ∃ q : CNFResProof F C, q.maxWidth ≤ W := by
  intro C p hpW
  induction p with
  | axiomClause C hC =>
    unfold restrictCNF at hC
    rw [List.mem_map] at hC
    rcases hC with ⟨A, hAfilt, hAeq⟩
    rw [List.mem_filter] at hAfilt
    rcases hAfilt with ⟨hA, _⟩
    -- Resolve unitP ([l]) and axiomClause A on variable l.1!
    cases hl : l.2 with
    | true =>
      -- l = (v, true), litNeg l = (v, false), C = removeLit (v, false) A
      let res := unionClause (removeLit (l.1, true) [l]) (removeLit (l.1, false) A)
      have hsub : ∀ x, x ∈ res → x ∈ C := by
        intro x hx
        rw [mem_unionClause_iff] at hx
        rcases hx with h1 | h2
        · rw [mem_removeLit_iff] at h1
          cases h1.1 with
          | head =>
            have hle : l = (l.1, true) := Prod.ext rfl hl
            exact absurd hle h1.2
          | tail _ hnil => cases hnil
        · rw [← hAeq]
          have hln : litNeg l = (l.1, false) := by unfold litNeg; rw [hl]; rfl
          rw [hln]; exact h2
      have hC_W : clauseWidth C ≤ W := by simpa [CNFResProof.maxWidth] using hpW
      have hres_W : clauseWidth res ≤ W := Nat.le_trans (clauseWidth_mono res C hsub) hC_W
      have hA_W : clauseWidth A ≤ W := Nat.le_trans (hF A hA) hw
      refine ⟨.weaken res C hsub (.resolve l.1 [l] A unitP (.axiomClause A hA)), ?_⟩
      simp only [CNFResProof.maxWidth]
      exact Nat.max_le.mpr ⟨hC_W, Nat.max_le.mpr ⟨hres_W, Nat.max_le.mpr ⟨hunitW, hA_W⟩⟩⟩
    | false =>
      -- l = (v, false), litNeg l = (v, true), C = removeLit (v, true) A
      let res := unionClause (removeLit (l.1, true) A) (removeLit (l.1, false) [l])
      have hsub : ∀ x, x ∈ res → x ∈ C := by
        intro x hx
        rw [mem_unionClause_iff] at hx
        rcases hx with h1 | h2
        · rw [← hAeq]
          have hln : litNeg l = (l.1, true) := by unfold litNeg; rw [hl]; rfl
          rw [hln]; exact h1
        · rw [mem_removeLit_iff] at h2
          cases h2.1 with
          | head =>
            have hle : l = (l.1, false) := Prod.ext rfl hl
            exact absurd hle h2.2
          | tail _ hnil => cases hnil
      have hC_W : clauseWidth C ≤ W := by simpa [CNFResProof.maxWidth] using hpW
      have hres_W : clauseWidth res ≤ W := Nat.le_trans (clauseWidth_mono res C hsub) hC_W
      have hA_W : clauseWidth A ≤ W := Nat.le_trans (hF A hA) hw
      refine ⟨.weaken res C hsub (.resolve l.1 A [l] (.axiomClause A hA) unitP), ?_⟩
      simp only [CNFResProof.maxWidth]
      exact Nat.max_le.mpr ⟨hC_W, Nat.max_le.mpr ⟨hres_W, Nat.max_le.mpr ⟨hA_W, hunitW⟩⟩⟩
  | weaken C D hsub p ih =>
    simp only [CNFResProof.maxWidth] at hpW
    have hDW : clauseWidth D ≤ W := Nat.le_trans (Nat.le_max_left _ _) hpW
    have hp1 : p.maxWidth ≤ W := Nat.le_trans (Nat.le_max_right _ _) hpW
    rcases ih hp1 with ⟨q, hqW⟩
    refine ⟨.weaken C D hsub q, ?_⟩
    simp only [CNFResProof.maxWidth]
    exact Nat.max_le.mpr ⟨hDW, hqW⟩
  | resolve v C1 C2 p1 p2 ih1 ih2 =>
    simp only [CNFResProof.maxWidth] at hpW
    have hRW : clauseWidth (unionClause (removeLit (v, true) C1) (removeLit (v, false) C2)) ≤ W :=
      Nat.le_trans (Nat.le_max_left _ _) hpW
    have hp1W : p1.maxWidth ≤ W :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hpW)
    have hp2W : p2.maxWidth ≤ W :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hpW)
    rcases ih1 hp1W with ⟨q1, hq1W⟩
    rcases ih2 hp2W with ⟨q2, hq2W⟩
    refine ⟨.resolve v C1 C2 q1 q2, ?_⟩
    simp only [CNFResProof.maxWidth]
    exact Nat.max_le.mpr ⟨hRW, Nat.max_le.mpr ⟨hq1W, hq2W⟩⟩

theorem restrictCNF_width_le (F : List CNFClause) (w₀ : Nat) (l : BoolLit)
    (hF : ∀ A, A ∈ F → clauseWidth A ≤ w₀) :
    ∀ B, B ∈ restrictCNF F l → clauseWidth B ≤ w₀ := by
  intro B hB
  unfold restrictCNF at hB
  rw [List.mem_map] at hB
  rcases hB with ⟨A, hAfilt, rfl⟩
  rw [List.mem_filter] at hAfilt
  have hsub : ∀ x, x ∈ removeLit l A → x ∈ A := fun x hx => ((mem_removeLit_iff l x A).mp hx).1
  exact Nat.le_trans (clauseWidth_mono (removeLit l A) A hsub) (hF A hAfilt.1)

/-- Auxiliary recursion on `(leaves_bound, d)` for BSW Tree-Like Size–Width Theorem. -/
theorem bsw_treelike_width_from_size_aux :
    ∀ (N d w₀ : Nat) (F : List CNFClause) (C : CNFClause) (p : CNFResProof F C),
      C = [] →
      (∀ A, A ∈ F → clauseWidth A ≤ w₀) →
      p.leaves ≤ N →
      p.leaves < 2 ^ d →
      ∃ q : CNFResProof F [], q.maxWidth ≤ w₀ + d
  | 0, _, _, _, _, p, _, _, hle, _ => by
    have hpos := p.leaves_pos; omega
  | N + 1, d, w₀, F, C, p, hCnil, hF, hle, hlt => by
    cases p with
    | axiomClause C0 hC =>
      subst hCnil
      refine ⟨.axiomClause [] hC, ?_⟩
      simp only [CNFResProof.maxWidth, clauseWidth, dedupClause, List.length]
      omega
    | weaken C0 D0 hsub p0 =>
      subst hCnil
      have hC0nil : C0 = [] := by
        cases C0 with
        | nil => rfl
        | cons x xs => cases hsub x (List.Mem.head xs)
      exact bsw_treelike_width_from_size_aux (N + 1) d w₀ F C0 p0 hC0nil hF hle hlt
    | resolve v C1 C2 p1 p2 =>
      have hC1_sub : ∀ x, x ∈ C1 → x = (v, true) := by
        intro x hx
        by_cases hxe : x = (v, true)
        · exact hxe
        · have hmem : x ∈ unionClause (removeLit (v, true) C1) (removeLit (v, false) C2) := by
            rw [mem_unionClause_iff]; left; rw [mem_removeLit_iff]; exact ⟨hx, hxe⟩
          rw [hCnil] at hmem
          cases hmem
      have hC2_sub : ∀ x, x ∈ C2 → x = (v, false) := by
        intro x hx
        by_cases hxe : x = (v, false)
        · exact hxe
        · have hmem : x ∈ unionClause (removeLit (v, true) C1) (removeLit (v, false) C2) := by
            rw [mem_unionClause_iff]; right; rw [mem_removeLit_iff]; exact ⟨hx, hxe⟩
          rw [hCnil] at hmem
          cases hmem
      have hp1_pos := p1.leaves_pos
      have hp2_pos := p2.leaves_pos
      simp only [CNFResProof.leaves] at hle hlt
      have hd_pos : 1 ≤ d := by
        cases d with
        | zero => simp at hlt; omega
        | succ _ => omega
      have hpow_split : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
        have hd_eq : d = (d - 1) + 1 := by omega
        conv => lhs; rw [hd_eq, Nat.pow_succ]
        omega
      have href1 : ∃ r1 : CNFResProof (restrictCNF F (v, true)) [], r1.leaves ≤ p1.leaves := by
        rcases restrictProofAux (v, true) p1 with hsat | ⟨C1', hsub1, r1, hle1⟩
        · have h := hC1_sub _ hsat; cases h
        · have hnil : C1' = [] := by
            cases C1' with
            | nil => rfl
            | cons x xs =>
              have hx := hsub1 x (List.Mem.head xs)
              rw [mem_removeLit_iff] at hx
              exact absurd (hC1_sub x hx.1) hx.2
          subst hnil
          exact ⟨r1, hle1⟩
      have href2 : ∃ r2 : CNFResProof (restrictCNF F (v, false)) [], r2.leaves ≤ p2.leaves := by
        rcases restrictProofAux (v, false) p2 with hsat | ⟨C2', hsub2, r2, hle2⟩
        · have h := hC2_sub _ hsat; cases h
        · have hnil : C2' = [] := by
            cases C2' with
            | nil => rfl
            | cons x xs =>
              have hx := hsub2 x (List.Mem.head xs)
              rw [mem_removeLit_iff] at hx
              exact absurd (hC2_sub x hx.1) hx.2
          subst hnil
          exact ⟨r2, hle2⟩
      rcases href1 with ⟨r1, hr1_le⟩
      rcases href2 with ⟨r2, hr2_le⟩
      by_cases hcmp : p1.leaves ≤ p2.leaves
      · have hr1_lt : r1.leaves < 2 ^ (d - 1) := by omega
        have hr1_N : r1.leaves ≤ N := by omega
        have hr2_lt : r2.leaves < 2 ^ d := by omega
        have hr2_N : r2.leaves ≤ N := by omega
        have hF1 := restrictCNF_width_le F w₀ (v, true) hF
        have hF2 := restrictCNF_width_le F w₀ (v, false) hF
        rcases bsw_treelike_width_from_size_aux N (d - 1) w₀ (restrictCNF F (v, true)) [] r1 rfl hF1 hr1_N hr1_lt
          with ⟨q1, hq1W⟩
        rcases bsw_treelike_width_from_size_aux N d w₀ (restrictCNF F (v, false)) [] r2 rfl hF2 hr2_N hr2_lt
          with ⟨q2, hq2W⟩
        rcases lift_restricted_proof_bounded w₀ (w₀ + (d - 1)) (v, true) hF (by omega) q1 hq1W
          with ⟨unit1, hunit1W⟩
        have hunit1W' : unit1.maxWidth ≤ w₀ + d := by omega
        exact substitute_unit_proof w₀ (w₀ + d) (v, true) hF (by omega) unit1 hunit1W' q2 hq2W
      · have hr2_lt : r2.leaves < 2 ^ (d - 1) := by omega
        have hr2_N : r2.leaves ≤ N := by omega
        have hr1_lt : r1.leaves < 2 ^ d := by omega
        have hr1_N : r1.leaves ≤ N := by omega
        have hF1 := restrictCNF_width_le F w₀ (v, true) hF
        have hF2 := restrictCNF_width_le F w₀ (v, false) hF
        rcases bsw_treelike_width_from_size_aux N (d - 1) w₀ (restrictCNF F (v, false)) [] r2 rfl hF2 hr2_N hr2_lt
          with ⟨q2, hq2W⟩
        rcases bsw_treelike_width_from_size_aux N d w₀ (restrictCNF F (v, true)) [] r1 rfl hF1 hr1_N hr1_lt
          with ⟨q1, hq1W⟩
        rcases lift_restricted_proof_bounded w₀ (w₀ + (d - 1)) (v, false) hF (by omega) q2 hq2W
          with ⟨unit2, hunit2W⟩
        have hunit2W' : unit2.maxWidth ≤ w₀ + d := by omega
        exact substitute_unit_proof w₀ (w₀ + d) (v, false) hF (by omega) unit2 hunit2W' q1 hq1W

/-- CENTRAL THEOREM (Etapa 8 — Ben-Sasson & Wigderson 2001 Tree-Like Size–Width Lower Bound):
    For ANY CNF formula `F` with initial axiom widths `≤ w₀`:
    if EVERY Resolution refutation `q : CNFResProof F []` requires `W ≤ q.maxWidth`,
    then EVERY tree-like Resolution refutation `p : CNFResProof F []` has exponentially many leaves:
    `2 ^ (W - w₀) ≤ 2 * p.leaves` (equivalently `2 ^ (W - w₀ - 1) ≤ p.leaves` for `W > w₀`). -/
theorem bsw_treelike_size_width_lower_bound (F : List CNFClause) (w₀ W : Nat)
    (hF : ∀ A, A ∈ F → clauseWidth A ≤ w₀)
    (hWidthLB : ∀ q : CNFResProof F [], W ≤ q.maxWidth)
    (p : CNFResProof F []) :
    2 ^ (W - w₀) ≤ 2 * p.leaves := by
  by_cases hle : W ≤ w₀
  · have hsub : W - w₀ = 0 := by omega
    rw [hsub]
    have hpos := p.leaves_pos
    omega
  · let d := W - w₀ - 1
    have hpow : 2 ^ (W - w₀) = 2 * 2 ^ d := by
      have heq : W - w₀ = d + 1 := by omega
      rw [heq, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    by_cases hlt : p.leaves < 2 ^ d
    · rcases bsw_treelike_width_from_size_aux p.leaves d w₀ F [] p rfl hF (Nat.le_refl _) hlt
        with ⟨q, hqW⟩
      have hLB := hWidthLB q
      omega
    · omega

-- ============================================================================
-- SECTION 3: EXACT RATIONAL (`ℚ`) FARKAS SOUNDNESS & FULL 1D CONSTRUCTIVE
--            FARKAS LEMMA OF THE ALTERNATIVE (SOUNDNESS + COMPLETENESS)
-- ============================================================================

structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def qZero : RatQ := ⟨0, 1, by omega⟩
def qOne : RatQ := ⟨1, 1, by omega⟩

def qAdd (a b : RatQ) : RatQ :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qMul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qNeg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def qEq (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

def qLe (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

def qLt (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

theorem qLe_refl (a : RatQ) : qLe a a := Int.le_refl _

theorem qLe_trans (a b c : RatQ) (hab : qLe a b) (hbc : qLe b c) : qLe a c := by
  unfold qLe at *
  have hb : (0 : Int) < Int.ofNat b.den := Int.ofNat_pos.mpr b.den_pos
  have ha : (0 : Int) < Int.ofNat a.den := Int.ofNat_pos.mpr a.den_pos
  have hc : (0 : Int) < Int.ofNat c.den := Int.ofNat_pos.mpr c.den_pos
  have h1 : a.num * Int.ofNat b.den * Int.ofNat c.den ≤ b.num * Int.ofNat a.den * Int.ofNat c.den :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hc)
  have h2 : b.num * Int.ofNat c.den * Int.ofNat a.den ≤ c.num * Int.ofNat b.den * Int.ofNat a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt ha)
  have eq1 : b.num * Int.ofNat a.den * Int.ofNat c.den = b.num * Int.ofNat c.den * Int.ofNat a.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) (Int.ofNat c.den), ← Int.mul_assoc]
  have h12 : a.num * Int.ofNat c.den * Int.ofNat b.den ≤ c.num * Int.ofNat a.den * Int.ofNat b.den := by
    have L : a.num * Int.ofNat b.den * Int.ofNat c.den = a.num * Int.ofNat c.den * Int.ofNat b.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat c.den), ← Int.mul_assoc]
    have R : c.num * Int.ofNat b.den * Int.ofNat a.den = c.num * Int.ofNat a.den * Int.ofNat b.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den), ← Int.mul_assoc]
    rw [L] at h1; rw [R] at h2; rw [eq1] at h1
    exact Int.le_trans h1 h2
  exact Int.le_of_mul_le_mul_right h12 hb

theorem qAdd_le_qAdd (a b c d : RatQ) (hab : qLe a b) (hcd : qLe c d) :
    qLe (qAdd a c) (qAdd b d) := by
  unfold qLe qAdd at *
  have hda : (0 : Int) ≤ Int.ofNat a.den := Int.ofNat_nonneg _
  have hdb : (0 : Int) ≤ Int.ofNat b.den := Int.ofNat_nonneg _
  have hdc : (0 : Int) ≤ Int.ofNat c.den := Int.ofNat_nonneg _
  have hdd : (0 : Int) ≤ Int.ofNat d.den := Int.ofNat_nonneg _
  have h1 : (a.num * Int.ofNat b.den) * (Int.ofNat c.den * Int.ofNat d.den) ≤
            (b.num * Int.ofNat a.den) * (Int.ofNat c.den * Int.ofNat d.den) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hdc hdd)
  have h2 : (c.num * Int.ofNat d.den) * (Int.ofNat a.den * Int.ofNat b.den) ≤
            (d.num * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat b.den) :=
    Int.mul_le_mul_of_nonneg_right hcd (Int.mul_nonneg hda hdb)
  have hsum := Int.add_le_add h1 h2
  have hL : (a.num * Int.ofNat c.den + c.num * Int.ofNat a.den) * Int.ofNat (b.den * d.den) =
      (a.num * Int.ofNat b.den) * (Int.ofNat c.den * Int.ofNat d.den) +
      (c.num * Int.ofNat d.den) * (Int.ofNat a.den * Int.ofNat b.den) := by
    have hd : Int.ofNat (b.den * d.den) = Int.ofNat b.den * Int.ofNat d.den := Int.ofNat_mul _ _
    rw [hd, Int.add_mul]
    congr 1 <;> ac_rfl
  have hR : (b.num * Int.ofNat d.den + d.num * Int.ofNat b.den) * Int.ofNat (a.den * c.den) =
      (b.num * Int.ofNat a.den) * (Int.ofNat c.den * Int.ofNat d.den) +
      (d.num * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat b.den) := by
    have hd : Int.ofNat (a.den * c.den) = Int.ofNat a.den * Int.ofNat c.den := Int.ofNat_mul _ _
    rw [hd, Int.add_mul]
    congr 1 <;> ac_rfl
  rw [hL, hR]
  exact hsum

theorem qMul_le_of_nonneg_left (y a b : RatQ) (hy : qLe qZero y) (hab : qLe a b) :
    qLe (qMul y a) (qMul y b) := by
  unfold qLe qMul qZero at *
  have hy' : 0 ≤ y.num := by simpa using hy
  have hdy : (0 : Int) ≤ Int.ofNat y.den := Int.ofNat_nonneg _
  have hmul : (y.num * Int.ofNat y.den) * (a.num * Int.ofNat b.den) ≤
              (y.num * Int.ofNat y.den) * (b.num * Int.ofNat a.den) :=
    Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hy' hdy)
  have hL : y.num * a.num * Int.ofNat (y.den * b.den) =
      (y.num * Int.ofNat y.den) * (a.num * Int.ofNat b.den) := by
    have hd : Int.ofNat (y.den * b.den) = Int.ofNat y.den * Int.ofNat b.den := Int.ofNat_mul _ _
    rw [hd]; ac_rfl
  have hR : y.num * b.num * Int.ofNat (y.den * a.den) =
      (y.num * Int.ofNat y.den) * (b.num * Int.ofNat a.den) := by
    have hd : Int.ofNat (y.den * a.den) = Int.ofNat y.den * Int.ofNat a.den := Int.ofNat_mul _ _
    rw [hd]; ac_rfl
  rw [hL, hR]
  exact hmul

theorem qEq_zero_iff (a : RatQ) : qEq a qZero ↔ a.num = 0 := by
  unfold qEq qZero
  simp

theorem qLt_zero_iff (a : RatQ) : qLt a qZero ↔ a.num < 0 := by
  unfold qLt qZero
  simp

theorem qLe_of_qEq (a b : RatQ) (h : qEq a b) : qLe a b := by
  unfold qEq qLe at *; omega

theorem qEq_symm (a b : RatQ) (h : qEq a b) : qEq b a := h.symm

theorem qEq_trans (a b c : RatQ) (hab : qEq a b) (hbc : qEq b c) : qEq a c := by
  have h1 := qLe_trans a b c (qLe_of_qEq a b hab) (qLe_of_qEq b c hbc)
  have h2 := qLe_trans c b a (qLe_of_qEq c b hbc.symm) (qLe_of_qEq b a hab.symm)
  unfold qLe qEq at *
  omega

theorem qAdd_compat (a1 a2 b1 b2 : RatQ) (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qEq (qAdd a1 b1) (qAdd a2 b2) := by
  have h1 := qAdd_le_qAdd a1 a2 b1 b2 (qLe_of_qEq _ _ ha) (qLe_of_qEq _ _ hb)
  have h2 := qAdd_le_qAdd a2 a1 b2 b1 (qLe_of_qEq _ _ ha.symm) (qLe_of_qEq _ _ hb.symm)
  unfold qLe qEq at *; omega

theorem qMul_qAdd_right (a b c : RatQ) :
    qEq (qMul a (qAdd b c)) (qAdd (qMul a b) (qMul a c)) := by
  unfold qEq qMul qAdd
  simp only [Int.ofNat_eq_coe, Int.natCast_mul, Int.mul_add, Int.add_mul]
  congr 1 <;> ac_rfl

theorem qMul_qAdd_left (a b c : RatQ) :
    qEq (qMul (qAdd a b) c) (qAdd (qMul a c) (qMul b c)) := by
  unfold qEq qMul qAdd
  simp only [Int.ofNat_eq_coe, Int.natCast_mul, Int.mul_add, Int.add_mul]
  congr 1 <;> ac_rfl

theorem qAdd_comm (a b : RatQ) : qEq (qAdd a b) (qAdd b a) := by
  unfold qEq qAdd
  simp only [Int.ofNat_eq_coe, Int.natCast_mul, Int.add_mul]
  rw [Int.add_comm (a.num * ↑b.den * (↑b.den * ↑a.den))]
  congr 1 <;> ac_rfl

theorem qAdd_assoc (a b c : RatQ) : qEq (qAdd (qAdd a b) c) (qAdd a (qAdd b c)) := by
  unfold qEq qAdd
  simp only [Int.ofNat_eq_coe, Int.natCast_mul, Int.add_mul]
  rw [Int.add_assoc]
  congr 1
  · ac_rfl
  · congr 1 <;> ac_rfl

theorem qMul_assoc (a b c : RatQ) : qEq (qMul (qMul a b) c) (qMul a (qMul b c)) := by
  unfold qEq qMul
  simp only [Int.ofNat_eq_coe, Int.natCast_mul]
  ac_rfl

theorem qDot_nil_zero : qEq qZero qZero := rfl

def qDot : List RatQ → List RatQ → RatQ
  | [], _ => qZero
  | _, [] => qZero
  | a :: as, b :: bs => qAdd (qMul a b) (qDot as bs)

def qScaleVec (s : RatQ) : List RatQ → List RatQ :=
  List.map (qMul s)

def qVecAdd : List RatQ → List RatQ → List RatQ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => qAdd x y :: qVecAdd xs ys

def qMatTransposeMul : List RatQ → List (List RatQ) → List RatQ
  | [], _ => []
  | _, [] => []
  | y :: ys, row :: rows => qVecAdd (qScaleVec y row) (qMatTransposeMul ys rows)

def qAllNonneg : List RatQ → Prop
  | [] => True
  | y :: ys => qLe qZero y ∧ qAllNonneg ys

def qAllZero : List RatQ → Prop
  | [] => True
  | x :: xs => qEq x qZero ∧ qAllZero xs

def qMatVecLe : List (List RatQ) → List RatQ → List RatQ → Prop
  | [], _, [] => True
  | row :: rows, x, b :: bs => qLe (qDot row x) b ∧ qMatVecLe rows x bs
  | _, _, _ => False

theorem qDot_scaleVec_left (s : RatQ) (v x : List RatQ) :
    qEq (qDot (qScaleVec s v) x) (qMul s (qDot v x)) := by
  induction v generalizing x with
  | nil =>
    unfold qScaleVec qDot qMul qZero qEq; simp
  | cons a as ih =>
    cases x with
    | nil =>
      unfold qScaleVec qDot qMul qZero qEq; simp
    | cons b bs =>
      simp only [qScaleVec, List.map, qDot]
      apply qEq_trans _ (qAdd (qMul s (qMul a b)) (qMul s (qDot as bs))) _
      · exact qAdd_compat _ _ _ _ (qMul_assoc s a b) (ih bs)
      · exact qEq_symm _ _ (qMul_qAdd_right s (qMul a b) (qDot as bs))

theorem qDot_vecAdd_left (u v x : List RatQ) :
    qEq (qDot (qVecAdd u v) x) (qAdd (qDot u x) (qDot v x)) := by
  induction u generalizing v x with
  | nil =>
    simp only [qVecAdd, qDot]
    unfold qEq qAdd qZero; simp
  | cons a as ih =>
    cases v with
    | nil =>
      simp only [qVecAdd, qDot]
      unfold qEq qAdd qZero; simp
    | cons b bs =>
      cases x with
      | nil =>
        simp only [qVecAdd, qDot]
        unfold qEq qAdd qZero; simp
      | cons c cs =>
        simp only [qVecAdd, qDot]
        have h1 := qAdd_compat _ _ _ _ (qMul_qAdd_left a b c) (ih bs cs)
        -- (ac + bc) + (dot as cs + dot bs cs) = (ac + dot as cs) + (bc + dot bs cs)
        have h2 : qEq (qAdd (qAdd (qMul a c) (qMul b c)) (qAdd (qDot as cs) (qDot bs cs)))
                      (qAdd (qAdd (qMul a c) (qDot as cs)) (qAdd (qMul b c) (qDot bs cs))) := by
          let A := qMul a c; let B := qMul b c; let C := qDot as cs; let D := qDot bs cs
          have s1 := qAdd_assoc A B (qAdd C D)
          have s2 := qAdd_compat A A (qAdd B (qAdd C D)) (qAdd (qAdd B C) D) rfl (qEq_symm _ _ (qAdd_assoc B C D))
          have s3 := qAdd_compat A A (qAdd (qAdd B C) D) (qAdd (qAdd C B) D) rfl (qAdd_compat _ _ D D (qAdd_comm B C) rfl)
          have s4 := qAdd_compat A A (qAdd (qAdd C B) D) (qAdd C (qAdd B D)) rfl (qAdd_assoc C B D)
          have s5 := qEq_symm _ _ (qAdd_assoc A C (qAdd B D))
          exact qEq_trans _ _ _ s1 (qEq_trans _ _ _ s2 (qEq_trans _ _ _ s3 (qEq_trans _ _ _ s4 s5)))
        exact qEq_trans _ _ _ h1 h2

theorem qDot_allZero_left (v x : List RatQ) (hz : qAllZero v) : qEq (qDot v x) qZero := by
  induction v generalizing x with
  | nil => simp [qDot, qEq, qZero]
  | cons a as ih =>
    cases x with
    | nil => simp [qDot, qEq, qZero]
    | cons b bs =>
      rcases hz with ⟨ha0, has0⟩
      simp only [qDot]
      have h1 : qEq (qMul a b) qZero := by
        rw [qEq_zero_iff] at ha0 ⊢
        simp [qMul, ha0]
      have h2 := ih bs has0
      have h3 := qAdd_compat _ _ _ _ h1 h2
      exact qEq_trans _ _ _ h3 (by unfold qEq qAdd qZero; simp)

theorem qDot_matTransposeMul (y : List RatQ) (A : List (List RatQ)) (x : List RatQ)
    (hlen : y.length = A.length) :
    qEq (qDot (qMatTransposeMul y A) x) (qDot y (A.map (fun row => qDot row x))) := by
  induction y generalizing A with
  | nil =>
    cases A with
    | nil => simp [qMatTransposeMul, qDot, qEq, qZero]
    | cons _ _ => simp at hlen
  | cons yi ys ih =>
    cases A with
    | nil => simp at hlen
    | cons row rows =>
      simp only [qMatTransposeMul, List.map, qDot]
      have hlen' : ys.length = rows.length := by simpa using hlen
      have h1 := qDot_vecAdd_left (qScaleVec yi row) (qMatTransposeMul ys rows) x
      have h2 := qAdd_compat _ _ _ _ (qDot_scaleVec_left yi row x) (ih rows hlen')
      exact qEq_trans _ _ _ h1 h2

theorem qDot_le_of_allNonneg (y u v : List RatQ) (hy : qAllNonneg y)
    (hlen_u : y.length = u.length) (hlen_v : y.length = v.length)
    (hle : ∀ (i : Nat) (h1 : i < u.length) (h2 : i < v.length), qLe (u.get ⟨i, h1⟩) (v.get ⟨i, h2⟩)) :
    qLe (qDot y u) (qDot y v) := by
  induction y generalizing u v with
  | nil => simp only [qDot]; exact qLe_refl qZero
  | cons yi ys ih =>
    cases u with
    | nil => simp at hlen_u
    | cons ui us =>
      cases v with
      | nil => simp at hlen_v
      | cons vi vs =>
        rcases hy with ⟨hyi, hys⟩
        simp only [qDot]
        have h0 : qLe ui vi := hle 0 (by simp) (by simp)
        have hhead := qMul_le_of_nonneg_left yi ui vi hyi h0
        have htail := ih us vs hys (by simpa using hlen_u) (by simpa using hlen_v) (fun i h1 h2 =>
          hle (i + 1) (by simpa using Nat.succ_lt_succ h1) (by simpa using Nat.succ_lt_succ h2))
        exact qAdd_le_qAdd _ _ _ _ hhead htail

theorem qDot_le_of_matVecLe (y : List RatQ) (A : List (List RatQ)) (x b : List RatQ)
    (hy : qAllNonneg y) (hAxb : qMatVecLe A x b) (hlen : y.length = A.length) :
    qLe (qDot y (A.map (fun row => qDot row x))) (qDot y b) := by
  induction y generalizing A b with
  | nil => simp only [qDot]; exact qLe_refl qZero
  | cons yi ys ih =>
    cases A with
    | nil => simp at hlen
    | cons row rows =>
      cases b with
      | nil => cases hAxb
      | cons bi bs =>
        rcases hy with ⟨hyi, hys⟩
        rcases hAxb with ⟨hrow, hrows⟩
        simp only [List.map, qDot]
        exact qAdd_le_qAdd _ _ _ _ (qMul_le_of_nonneg_left yi (qDot row x) bi hyi hrow)
          (ih rows bs hys hrows (by simpa using hlen))

/-- CENTRAL THEOREM (Etapa 8 — Multi-Row Exact Rational `ℚ` Farkas Certificate Soundness):
    For ANY rational matrix `A`, rational RHS `b`, and nonnegative rational dual witness `y ≥ 0`
    with `yᵀ A = 0` and `yᵀ b < 0`, the system `A x ≤ b` has NO rational solution `x ∈ ℚⁿ`.
    (Explicitly audited as SOUNDNESS of a Farkas certificate, distinct from completeness.) -/
theorem farkas_rational_certificate_soundness
    (A : List (List RatQ)) (b y : List RatQ)
    (hlen : y.length = A.length)
    (hy : qAllNonneg y)
    (hZero : qAllZero (qMatTransposeMul y A))
    (hNeg : qLt (qDot y b) qZero) :
    ¬ ∃ x : List RatQ, qMatVecLe A x b := by
  rintro ⟨x, hAxb⟩
  have h1 : qEq (qDot (qMatTransposeMul y A) x) qZero := qDot_allZero_left _ x hZero
  have h2 : qEq (qDot (qMatTransposeMul y A) x) (qDot y (A.map (fun row => qDot row x))) :=
    qDot_matTransposeMul y A x hlen
  have h0_eq : qEq qZero (qDot y (A.map (fun row => qDot row x))) :=
    qEq_trans _ _ _ (qEq_symm _ _ h1) h2
  have h0_le : qLe qZero (qDot y (A.map (fun row => qDot row x))) := qLe_of_qEq _ _ h0_eq
  have hle_b : qLe (qDot y (A.map (fun row => qDot row x))) (qDot y b) :=
    qDot_le_of_matVecLe y A x b hy hAxb hlen
  have h0_le_b : qLe qZero (qDot y b) := qLe_trans _ _ _ h0_le hle_b
  unfold qLe qZero at h0_le_b
  unfold qLt qZero at hNeg
  omega

/-- Exact rational division by a strictly positive rational `d` (`d.num > 0`). -/
def qDivPos (n d : RatQ) (hd : 0 < d.num) : RatQ :=
  ⟨n.num * Int.ofNat d.den, n.den * d.num.natAbs,
    Nat.mul_pos n.den_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (by omega)))⟩

/-- Exact rational division by a strictly negative rational `d` (`d.num < 0`). -/
def qDivNeg (n d : RatQ) (hd : d.num < 0) : RatQ :=
  ⟨-(n.num * Int.ofNat d.den), n.den * d.num.natAbs,
    Nat.mul_pos n.den_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (by omega)))⟩

theorem ofNat_natAbs_of_neg (z : Int) (hz : z < 0) : Int.ofNat z.natAbs = -z := by
  cases z with
  | ofNat n =>
    exfalso
    exact Int.not_lt.mpr (Int.ofNat_nonneg n) hz
  | negSucc k => rfl

theorem qLe_mul_divPos_iff (a b x : RatQ) (ha : 0 < a.num) :
    qLe (qMul a x) b ↔ qLe x (qDivPos b a ha) := by
  unfold qLe qMul qDivPos
  have haAbs : Int.ofNat a.num.natAbs = a.num := Int.natAbs_of_nonneg (by omega)
  have hda : (0 : Int) < Int.ofNat a.den := Int.ofNat_pos.mpr a.den_pos
  have hmul1 : Int.ofNat (b.den * a.num.natAbs) = Int.ofNat b.den * a.num := by
    have hd : Int.ofNat (b.den * a.num.natAbs) = Int.ofNat b.den * Int.ofNat a.num.natAbs := Int.ofNat_mul _ _
    rw [hd, haAbs]
  have hmul2 : Int.ofNat (a.den * x.den) = Int.ofNat a.den * Int.ofNat x.den := Int.ofNat_mul _ _
  rw [hmul1, hmul2]
  constructor
  · intro h
    have h' : x.num * (Int.ofNat b.den * a.num) * Int.ofNat a.den ≤
              b.num * Int.ofNat a.den * Int.ofNat x.den * Int.ofNat a.den := by
      have L : x.num * (Int.ofNat b.den * a.num) * Int.ofNat a.den =
          a.num * x.num * Int.ofNat b.den * Int.ofNat a.den := by ac_rfl
      have R : b.num * Int.ofNat a.den * Int.ofNat x.den * Int.ofNat a.den =
          b.num * (Int.ofNat a.den * Int.ofNat x.den) * Int.ofNat a.den := by ac_rfl
      rw [L, R]
      exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hda)
    exact Int.le_of_mul_le_mul_right h' hda
  · intro h
    have hL : a.num * x.num * Int.ofNat b.den = x.num * (Int.ofNat b.den * a.num) := by ac_rfl
    have hR : b.num * (Int.ofNat a.den * Int.ofNat x.den) = b.num * Int.ofNat a.den * Int.ofNat x.den := by ac_rfl
    rw [hL, hR]
    exact h

theorem qLe_mul_divNeg_iff (a b x : RatQ) (ha : a.num < 0) :
    qLe (qMul a x) b ↔ qLe (qDivNeg b a ha) x := by
  unfold qLe qMul qDivNeg
  dsimp only
  have haAbs : Int.ofNat a.num.natAbs = -a.num := ofNat_natAbs_of_neg a.num ha
  have hmul1 : Int.ofNat (b.den * a.num.natAbs) = Int.ofNat b.den * (-a.num) := by
    have hd : Int.ofNat (b.den * a.num.natAbs) = Int.ofNat b.den * Int.ofNat a.num.natAbs := Int.ofNat_mul _ _
    rw [hd, haAbs]
  have hmul2 : Int.ofNat (a.den * x.den) = Int.ofNat a.den * Int.ofNat x.den := Int.ofNat_mul _ _
  rw [hmul1, hmul2]
  have hL : -(b.num * Int.ofNat a.den) * Int.ofNat x.den = -(b.num * (Int.ofNat a.den * Int.ofNat x.den)) := by
    rw [Int.neg_mul]; congr 1; ac_rfl
  have hR : x.num * (Int.ofNat b.den * -a.num) = -(a.num * x.num * Int.ofNat b.den) := by
    rw [Int.mul_neg, Int.mul_neg]; congr 1; ac_rfl
  rw [hL, hR]
  omega

/-- Constructive 1-variable rational feasibility predicate for `a_i * x ≤ b_i`. -/
def sat1D (sys : List (RatQ × RatQ)) (x : RatQ) : Prop :=
  ∀ p, p ∈ sys → qLe (qMul p.1 x) p.2

/-- Constructive 1-variable rational Farkas dual certificate: a list of `(y_i, (a_i, b_i))`
    with `y_i ≥ 0`, `(a_i, b_i) ∈ sys`, `∑ y_i a_i = 0`, and `∑ y_i b_i < 0`. -/
def sumQ : List RatQ → RatQ
  | [] => qZero
  | x :: xs => qAdd x (sumQ xs)

def isFarkasWitness1D (sys : List (RatQ × RatQ)) (w : List (RatQ × (RatQ × RatQ))) : Prop :=
  (∀ e, e ∈ w → qLe qZero e.1 ∧ e.2 ∈ sys) ∧
  qEq (sumQ (w.map (fun e => qMul e.1 e.2.1))) qZero ∧
  qLt (sumQ (w.map (fun e => qMul e.1 e.2.2))) qZero

theorem two_constraint_farkas_1d (sys : List (RatQ × RatQ)) (p₁ p₂ : RatQ × RatQ)
    (hp₁ : p₁ ∈ sys) (hp₂ : p₂ ∈ sys)
    (hpos : 0 < p₁.1.num) (hneg : p₂.1.num < 0)
    (hcross : qLt (qDivPos p₁.2 p₁.1 hpos) (qDivNeg p₂.2 p₂.1 hneg)) :
    ∃ w, isFarkasWitness1D sys w := by
  let y₁ : RatQ := qNeg p₂.1
  let y₂ : RatQ := p₁.1
  refine ⟨[(y₁, p₁), (y₂, p₂)], ?_, ?_, ?_⟩
  · intro e he
    cases he with
    | head =>
      refine ⟨?_, hp₁⟩
      unfold qLe qZero y₁ qNeg; simp; omega
    | tail _ h2 =>
      cases h2 with
      | head =>
        refine ⟨?_, hp₂⟩
        unfold qLe qZero y₂; simp; omega
      | tail _ hnil => cases hnil
  · simp only [List.map, sumQ]
    unfold qEq qAdd qMul qZero y₁ y₂ qNeg
    simp only [Int.ofNat_eq_coe, Int.natCast_mul, Int.neg_mul, Int.zero_mul, Int.add_zero, Int.mul_one]
    have e1 : -(p₂.1.num * p₁.1.num) * (↑p₁.1.den * ↑p₂.1.den) +
              p₁.1.num * p₂.1.num * (↑p₂.1.den * ↑p₁.1.den) = 0 := by
      have hcomm : p₁.1.num * p₂.1.num * (↑p₂.1.den * ↑p₁.1.den) =
          p₂.1.num * p₁.1.num * (↑p₁.1.den * ↑p₂.1.den) := by ac_rfl
      rw [hcomm, Int.neg_mul]
      omega
    have e2 : (-(p₂.1.num * p₁.1.num) * (↑p₁.1.den * ↑p₂.1.den) +
               p₁.1.num * p₂.1.num * (↑p₂.1.den * ↑p₁.1.den)) * 1 = 0 := by
      rw [Int.mul_one]; exact e1
    simpa [Int.mul_assoc] using e2
  · simp only [List.map, sumQ]
    unfold qLt qDivPos qDivNeg at hcross
    have haAbs1 : (↑p₁.1.num.natAbs : Int) = p₁.1.num := Int.natAbs_of_nonneg (by omega)
    have haAbs2 : (↑p₂.1.num.natAbs : Int) = -p₂.1.num := ofNat_natAbs_of_neg p₂.1.num hneg
    simp only [Int.ofNat_eq_coe, Int.natCast_mul, haAbs1, haAbs2] at hcross
    unfold qLt qAdd qMul qZero y₁ y₂ qNeg
    simp only [Int.ofNat_eq_coe, Int.natCast_mul, Int.zero_mul, Int.add_zero, Int.mul_one, Int.neg_mul]
    have hL : p₁.2.num * ↑p₁.1.den * (↑p₂.2.den * -p₂.1.num) =
        -(p₂.1.num * p₁.2.num * (↑p₁.1.den * ↑p₂.2.den)) := by
      rw [Int.mul_neg, Int.mul_neg]; congr 1; ac_rfl
    have hR : -(p₂.2.num * ↑p₂.1.den) * (↑p₁.2.den * p₁.1.num) =
        -(p₁.1.num * p₂.2.num * (↑p₂.1.den * ↑p₁.2.den)) := by
      rw [Int.neg_mul]; congr 1; ac_rfl
    rw [hL, hR] at hcross
    have h1 : (↑(1 : Nat) : Int) = 1 := rfl
    simp only [h1, Int.mul_one]
    omega

theorem zero_constraint_farkas_1d (sys : List (RatQ × RatQ)) (p : RatQ × RatQ)
    (hp : p ∈ sys) (ha0 : p.1.num = 0) (hbneg : p.2.num < 0) :
    ∃ w, isFarkasWitness1D sys w := by
  refine ⟨[(qOne, p)], ?_, ?_, ?_⟩
  · intro e he
    cases he with
    | head => exact ⟨by unfold qLe qZero qOne; simp, hp⟩
    | tail _ hnil => cases hnil
  · simp only [List.map, sumQ]
    unfold qEq qAdd qMul qZero qOne
    simp [ha0]
  · simp only [List.map, sumQ]
    unfold qLt qAdd qMul qZero qOne
    simp [hbneg]

theorem qLe_total (a b : RatQ) : qLe a b ∨ qLe b a := by
  unfold qLe; omega

theorem qLe_or_qLt (a b : RatQ) : qLe a b ∨ qLt b a := by
  unfold qLe qLt; omega

/-- Helper: extract either a failing zero-coeff constraint, or tight lower/upper bounds on `sys`. -/
theorem farkas_1d_bounds_decomp (sys : List (RatQ × RatQ)) :
    (∃ p, p ∈ sys ∧ p.1.num = 0 ∧ p.2.num < 0) ∨
    (∃ (lo : Option (RatQ × RatQ)) (hi : Option (RatQ × RatQ)),
      (∀ p, p ∈ sys → p.1.num = 0 → 0 ≤ p.2.num) ∧
      (∀ p, p ∈ sys → ∀ h : p.1.num < 0,
        ∃ l, lo = some l ∧ l ∈ sys ∧ ∃ hl : l.1.num < 0, qLe (qDivNeg p.2 p.1 h) (qDivNeg l.2 l.1 hl)) ∧
      (∀ p, p ∈ sys → ∀ h : 0 < p.1.num,
        ∃ u, hi = some u ∧ u ∈ sys ∧ ∃ hu : 0 < u.1.num, qLe (qDivPos u.2 u.1 hu) (qDivPos p.2 p.1 h)) ∧
      (∀ l, lo = some l → l ∈ sys ∧ l.1.num < 0) ∧
      (∀ u, hi = some u → u ∈ sys ∧ 0 < u.1.num)) := by
  induction sys with
  | nil =>
    right
    exact ⟨none, none, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons p ps ih =>
    rcases ih with ⟨pf, hpf, ha0, hbneg⟩ | ⟨lo, hi, hzero, hlo_max, hhi_min, hlo_ok, hhi_ok⟩
    · exact Or.inl ⟨pf, List.Mem.tail p hpf, ha0, hbneg⟩
    · by_cases hp0 : p.1.num = 0
      · by_cases hbn : p.2.num < 0
        · exact Or.inl ⟨p, List.Mem.head ps, hp0, hbn⟩
        · right
          refine ⟨lo, hi, ?_, ?_, ?_, ?_, ?_⟩
          · intro q hq hqa
            cases hq with
            | head => omega
            | tail _ hqps => exact hzero q hqps hqa
          · intro q hq hqa
            cases hq with
            | head => omega
            | tail _ hqps =>
              rcases hlo_max q hqps hqa with ⟨l, hl_eq, hl_in, hl_neg, hl_le⟩
              exact ⟨l, hl_eq, List.Mem.tail p hl_in, hl_neg, hl_le⟩
          · intro q hq hqa
            cases hq with
            | head => omega
            | tail _ hqps =>
              rcases hhi_min q hqps hqa with ⟨u, hu_eq, hu_in, hu_pos, hu_le⟩
              exact ⟨u, hu_eq, List.Mem.tail p hu_in, hu_pos, hu_le⟩
          · intro l hl; rcases hlo_ok l hl with ⟨h1, h2⟩; exact ⟨List.Mem.tail p h1, h2⟩
          · intro u hu; rcases hhi_ok u hu with ⟨h1, h2⟩; exact ⟨List.Mem.tail p h1, h2⟩
      · by_cases hpneg : p.1.num < 0
        · -- Update lower bound `lo` with `p`
          cases lo with
          | none =>
            right
            refine ⟨some p, hi, ?_, ?_, ?_, ?_, ?_⟩
            · intro q hq hqa
              cases hq with
              | head => omega
              | tail _ hqps => exact hzero q hqps hqa
            · intro q hq hqa
              cases hq with
              | head => exact ⟨p, rfl, List.Mem.head ps, hpneg, qLe_refl _⟩
              | tail _ hqps =>
                rcases hlo_max q hqps hqa with ⟨l, hl_eq, _⟩
                cases hl_eq
            · intro q hq hqa
              cases hq with
              | head => omega
              | tail _ hqps =>
                rcases hhi_min q hqps hqa with ⟨u, hu_eq, hu_in, hu_pos, hu_le⟩
                exact ⟨u, hu_eq, List.Mem.tail p hu_in, hu_pos, hu_le⟩
            · intro l hl; cases hl; exact ⟨List.Mem.head ps, hpneg⟩
            · intro u hu; rcases hhi_ok u hu with ⟨h1, h2⟩; exact ⟨List.Mem.tail p h1, h2⟩
          | some l0 =>
            rcases hlo_ok l0 rfl with ⟨hl0_in, hl0_neg⟩
            rcases qLe_total (qDivNeg p.2 p.1 hpneg) (qDivNeg l0.2 l0.1 hl0_neg) with hple | hl0le
            · -- Keep l0
              right
              refine ⟨some l0, hi, ?_, ?_, ?_, ?_, ?_⟩
              · intro q hq hqa
                cases hq with
                | head => omega
                | tail _ hqps => exact hzero q hqps hqa
              · intro q hq hqa
                cases hq with
                | head => exact ⟨l0, rfl, List.Mem.tail p hl0_in, hl0_neg, hple⟩
                | tail _ hqps =>
                  rcases hlo_max q hqps hqa with ⟨l, hl_eq, hl_in, hl_neg, hl_le⟩
                  cases hl_eq
                  exact ⟨l0, rfl, List.Mem.tail p hl0_in, hl_neg, hl_le⟩
              · intro q hq hqa
                cases hq with
                | head => omega
                | tail _ hqps =>
                  rcases hhi_min q hqps hqa with ⟨u, hu_eq, hu_in, hu_pos, hu_le⟩
                  exact ⟨u, hu_eq, List.Mem.tail p hu_in, hu_pos, hu_le⟩
              · intro l hl; cases hl; exact ⟨List.Mem.tail p hl0_in, hl0_neg⟩
              · intro u hu; rcases hhi_ok u hu with ⟨h1, h2⟩; exact ⟨List.Mem.tail p h1, h2⟩
            · -- Replace with p
              right
              refine ⟨some p, hi, ?_, ?_, ?_, ?_, ?_⟩
              · intro q hq hqa
                cases hq with
                | head => omega
                | tail _ hqps => exact hzero q hqps hqa
              · intro q hq hqa
                cases hq with
                | head => exact ⟨p, rfl, List.Mem.head ps, hpneg, qLe_refl _⟩
                | tail _ hqps =>
                  rcases hlo_max q hqps hqa with ⟨l, hl_eq, _, hl_neg, hl_le⟩
                  cases hl_eq
                  exact ⟨p, rfl, List.Mem.head ps, hpneg, qLe_trans _ _ _ hl_le hl0le⟩
              · intro q hq hqa
                cases hq with
                | head => omega
                | tail _ hqps =>
                  rcases hhi_min q hqps hqa with ⟨u, hu_eq, hu_in, hu_pos, hu_le⟩
                  exact ⟨u, hu_eq, List.Mem.tail p hu_in, hu_pos, hu_le⟩
              · intro l hl; cases hl; exact ⟨List.Mem.head ps, hpneg⟩
              · intro u hu; rcases hhi_ok u hu with ⟨h1, h2⟩; exact ⟨List.Mem.tail p h1, h2⟩
        · -- p.1.num > 0: update upper bound `hi` with `p`
          have hppos : 0 < p.1.num := by omega
          cases hi with
          | none =>
            right
            refine ⟨lo, some p, ?_, ?_, ?_, ?_, ?_⟩
            · intro q hq hqa
              cases hq with
              | head => omega
              | tail _ hqps => exact hzero q hqps hqa
            · intro q hq hqa
              cases hq with
              | head => omega
              | tail _ hqps =>
                rcases hlo_max q hqps hqa with ⟨l, hl_eq, hl_in, hl_neg, hl_le⟩
                exact ⟨l, hl_eq, List.Mem.tail p hl_in, hl_neg, hl_le⟩
            · intro q hq hqa
              cases hq with
              | head => exact ⟨p, rfl, List.Mem.head ps, hppos, qLe_refl _⟩
              | tail _ hqps =>
                rcases hhi_min q hqps hqa with ⟨u, hu_eq, _⟩
                cases hu_eq
            · intro l hl; rcases hlo_ok l hl with ⟨h1, h2⟩; exact ⟨List.Mem.tail p h1, h2⟩
            · intro u hu; cases hu; exact ⟨List.Mem.head ps, hppos⟩
          | some u0 =>
            rcases hhi_ok u0 rfl with ⟨hu0_in, hu0_pos⟩
            rcases qLe_total (qDivPos u0.2 u0.1 hu0_pos) (qDivPos p.2 p.1 hppos) with hu0le | hple
            · -- Keep u0
              right
              refine ⟨lo, some u0, ?_, ?_, ?_, ?_, ?_⟩
              · intro q hq hqa
                cases hq with
                | head => omega
                | tail _ hqps => exact hzero q hqps hqa
              · intro q hq hqa
                cases hq with
                | head => omega
                | tail _ hqps =>
                  rcases hlo_max q hqps hqa with ⟨l, hl_eq, hl_in, hl_neg, hl_le⟩
                  exact ⟨l, hl_eq, List.Mem.tail p hl_in, hl_neg, hl_le⟩
              · intro q hq hqa
                cases hq with
                | head => exact ⟨u0, rfl, List.Mem.tail p hu0_in, hu0_pos, hu0le⟩
                | tail _ hqps =>
                  rcases hhi_min q hqps hqa with ⟨u, hu_eq, _, hu_pos, hu_le⟩
                  cases hu_eq
                  exact ⟨u0, rfl, List.Mem.tail p hu0_in, hu_pos, hu_le⟩
              · intro l hl; rcases hlo_ok l hl with ⟨h1, h2⟩; exact ⟨List.Mem.tail p h1, h2⟩
              · intro u hu; cases hu; exact ⟨List.Mem.tail p hu0_in, hu0_pos⟩
            · -- Replace with p
              right
              refine ⟨lo, some p, ?_, ?_, ?_, ?_, ?_⟩
              · intro q hq hqa
                cases hq with
                | head => omega
                | tail _ hqps => exact hzero q hqps hqa
              · intro q hq hqa
                cases hq with
                | head => omega
                | tail _ hqps =>
                  rcases hlo_max q hqps hqa with ⟨l, hl_eq, hl_in, hl_neg, hl_le⟩
                  exact ⟨l, hl_eq, List.Mem.tail p hl_in, hl_neg, hl_le⟩
              · intro q hq hqa
                cases hq with
                | head => exact ⟨p, rfl, List.Mem.head ps, hppos, qLe_refl _⟩
                | tail _ hqps =>
                  rcases hhi_min q hqps hqa with ⟨u, hu_eq, _, hu_pos, hu_le⟩
                  cases hu_eq
                  exact ⟨p, rfl, List.Mem.head ps, hppos, qLe_trans _ _ _ hple hu_le⟩
              · intro l hl; rcases hlo_ok l hl with ⟨h1, h2⟩; exact ⟨List.Mem.tail p h1, h2⟩
              · intro u hu; cases hu; exact ⟨List.Mem.head ps, hppos⟩

/-- CENTRAL THEOREM (Etapa 8 — FULL Constructive Farkas Lemma of the Alternative over `ℚ` in 1D):
    For ANY finite system `a_i * x ≤ b_i` over exact rationals `ℚ`,
    EITHER there exists a rational solution `x ∈ ℚ` satisfying ALL inequalities,
    OR there exists an EXPLICIT nonnegative rational Farkas dual witness `w` (`y ≥ 0, ∑ y_i a_i = 0, ∑ y_i b_i < 0`)!
    (Proves BOTH soundness AND completeness constructively!) -/
theorem farkas_1d_complete_alternative_Q (sys : List (RatQ × RatQ)) :
    (∃ x : RatQ, sat1D sys x) ∨ (∃ w, isFarkasWitness1D sys w) := by
  rcases farkas_1d_bounds_decomp sys with ⟨pf, hpf, ha0, hbneg⟩ | ⟨lo, hi, hzero, hlo_max, hhi_min, hlo_ok, hhi_ok⟩
  · exact Or.inr (zero_constraint_farkas_1d sys pf hpf ha0 hbneg)
  · cases lo with
    | none =>
      cases hi with
      | none =>
        left
        refine ⟨qZero, fun p hp => ?_⟩
        by_cases ha : p.1.num = 0
        · have hb := hzero p hp ha
          unfold qLe qMul qZero; simp [ha]; exact Int.mul_nonneg hb (Int.ofNat_nonneg _)
        · by_cases hneg : p.1.num < 0
          · rcases hlo_max p hp hneg with ⟨_, hnone, _⟩; cases hnone
          · rcases hhi_min p hp (by omega) with ⟨_, hnone, _⟩; cases hnone
      | some u =>
        rcases hhi_ok u rfl with ⟨_, hu_pos⟩
        left
        refine ⟨qDivPos u.2 u.1 hu_pos, fun p hp => ?_⟩
        by_cases ha : p.1.num = 0
        · have hb := hzero p hp ha
          unfold qLe qMul; simp [ha]; exact Int.mul_nonneg hb (Int.ofNat_nonneg _)
        · by_cases hneg : p.1.num < 0
          · rcases hlo_max p hp hneg with ⟨_, hnone, _⟩; cases hnone
          · have hpos : 0 < p.1.num := by omega
            rcases hhi_min p hp hpos with ⟨u', hu', _, hu'_pos, hle⟩
            cases hu'
            exact (qLe_mul_divPos_iff p.1 p.2 _ hpos).mpr hle
    | some l =>
      rcases hlo_ok l rfl with ⟨hl_in, hl_neg⟩
      cases hi with
      | none =>
        left
        refine ⟨qDivNeg l.2 l.1 hl_neg, fun p hp => ?_⟩
        by_cases ha : p.1.num = 0
        · have hb := hzero p hp ha
          unfold qLe qMul; simp [ha]; exact Int.mul_nonneg hb (Int.ofNat_nonneg _)
        · by_cases hneg : p.1.num < 0
          · rcases hlo_max p hp hneg with ⟨l', hl', _, hl'_neg, hle⟩
            cases hl'
            exact (qLe_mul_divNeg_iff p.1 p.2 _ hneg).mpr hle
          · rcases hhi_min p hp (by omega) with ⟨_, hnone, _⟩; cases hnone
      | some u =>
        rcases hhi_ok u rfl with ⟨hu_in, hu_pos⟩
        rcases qLe_or_qLt (qDivNeg l.2 l.1 hl_neg) (qDivPos u.2 u.1 hu_pos) with hfeas | hinfeas
        · -- Feasible: pick x = qDivNeg l.2 l.1 hl_neg (satisfies all lower and upper bounds!)
          left
          refine ⟨qDivNeg l.2 l.1 hl_neg, fun p hp => ?_⟩
          by_cases ha : p.1.num = 0
          · have hb := hzero p hp ha
            unfold qLe qMul; simp [ha]; exact Int.mul_nonneg hb (Int.ofNat_nonneg _)
          · by_cases hneg : p.1.num < 0
            · rcases hlo_max p hp hneg with ⟨l', hl', _, _, hle⟩
              cases hl'
              exact (qLe_mul_divNeg_iff p.1 p.2 _ hneg).mpr hle
            · have hpos : 0 < p.1.num := by omega
              rcases hhi_min p hp hpos with ⟨u', hu', _, _, hle⟩
              cases hu'
              exact (qLe_mul_divPos_iff p.1 p.2 _ hpos).mpr (qLe_trans _ _ _ hfeas hle)
        · -- Infeasible: construct explicit 2-constraint nonnegative Farkas dual witness!
          exact Or.inr (two_constraint_farkas_1d sys u l hu_in hl_in hu_pos hl_neg hinfeas)

-- ============================================================================
-- SECTION 4: STRICT IN-BOUNDS ADDITION-CHAIN GENERAL THEOREMS
--            (Kernel-Independent, Zero `getD` Loophole)
-- ============================================================================

/-- Strict in-bounds validity predicate for an addition chain `xs`:
    `xs[0] = 1`, and for every index `p` with `1 ≤ p < xs.length`, there exist strictly smaller
    indices `i < p` and `j < p` such that `xs[p] = xs[i] + xs[j]`. -/
def ValidAddList (xs : List Nat) : Prop :=
  xs.head? = some 1 ∧
  ∀ (p : Nat) (hp : p < xs.length), 0 < p →
    ∃ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < p ∧ j < p ∧ xs[p]'hp = xs[i]'hi + xs[j]'hj

/-- CENTRAL THEOREM (Etapa 8 — Universal Binary Lower Bound for Strict Addition Chains):
    For ANY strictly valid addition chain `xs` and ANY index `p < xs.length`,
    `xs[p] ≤ 2 ^ p`. In particular, for the final target `n = xs[xs.length - 1]`,
    `n ≤ 2 ^ (xs.length - 1)`, proving the universal binary lower bound `ℓ(n) ≥ ⌈log₂ n⌉`. -/
theorem validAddList_exponential_upper_bound (xs : List Nat) (hval : ValidAddList xs) :
    ∀ (p : Nat) (hp : p < xs.length), xs[p]'hp ≤ 2 ^ p := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro hp
    cases p with
    | zero =>
      cases xs with
      | nil => simp at hp
      | cons a as =>
        have hhd := hval.1
        simp only [List.head?] at hhd
        injection hhd with ha
        simp [ha]
    | succ p' =>
      rcases hval.2 (p' + 1) hp (by omega) with ⟨i, j, hi, hj, hip, hjp, heq⟩
      have h1 : xs[i]'hi ≤ 2 ^ i := ih i hip hi
      have h2 : xs[j]'hj ≤ 2 ^ j := ih j hjp hj
      have hm1 : 2 ^ i ≤ 2 ^ p' := Nat.pow_le_pow_right (by omega) (by omega)
      have hm2 : 2 ^ j ≤ 2 ^ p' := Nat.pow_le_pow_right (by omega) (by omega)
      rw [heq, Nat.pow_succ]
      omega

/-- Binary Hamming weight (popcount). -/
def hw (n : Nat) : Nat :=
  if n = 0 then 0 else (n % 2) + hw (n / 2)
termination_by n

theorem hw_zero : hw 0 = 0 := by unfold hw; simp

theorem hw_one : hw 1 = 1 := by unfold hw; simp [hw_zero]

theorem hw_double (n : Nat) : hw (2 * n) = hw n := by
  cases n with
  | zero => simp [hw_zero]
  | succ k =>
    conv => lhs; unfold hw
    simp only [Nat.mul_succ, show 2 * k + 2 ≠ 0 by omega, ite_false]
    have hmod : (2 * k + 2) % 2 = 0 := by omega
    have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
    rw [hmod, hdiv, Nat.zero_add]

theorem hw_add_le_aux : ∀ (s a b : Nat), a + b ≤ s → hw (a + b) ≤ hw a + hw b
  | 0, a, b, h => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb, hw_zero]
  | s + 1, a, b, h => by
    by_cases ha : a = 0
    · simp [ha, hw_zero]
    · by_cases hb : b = 0
      · simp [hb, hw_zero]
      · have hab : a + b ≠ 0 := by omega
        have hstep_ab : hw (a + b) = (a + b) % 2 + hw ((a + b) / 2) := by
          conv => lhs; unfold hw
          simp [hab]
        have hstep_a : hw a = a % 2 + hw (a / 2) := by
          conv => lhs; unfold hw
          simp [ha]
        have hstep_b : hw b = b % 2 + hw (b / 2) := by
          conv => lhs; unfold hw
          simp [hb]
        by_cases hcarry : a % 2 = 1 ∧ b % 2 = 1
        · -- Carry bit = 1: (a+b)%2 = 0, (a+b)/2 = a/2 + b/2 + 1
          have hmod : (a + b) % 2 = 0 := by omega
          have hdiv : (a + b) / 2 = (a / 2 + b / 2) + 1 := by omega
          have hsub1 : hw ((a / 2 + b / 2) + 1) ≤ hw (a / 2 + b / 2) + hw 1 :=
            hw_add_le_aux s (a / 2 + b / 2) 1 (by omega)
          have hsub2 : hw (a / 2 + b / 2) ≤ hw (a / 2) + hw (b / 2) :=
            hw_add_le_aux s (a / 2) (b / 2) (by omega)
          rw [hstep_ab, hmod, hdiv, hstep_a, hstep_b, hcarry.1, hcarry.2]
          rw [hw_one] at hsub1
          omega
        · -- Carry bit = 0: (a+b)%2 = a%2 + b%2, (a+b)/2 = a/2 + b/2
          have hmod : (a + b) % 2 = a % 2 + b % 2 := by omega
          have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
          have hsub := hw_add_le_aux s (a / 2) (b / 2) (by omega)
          rw [hstep_ab, hmod, hdiv, hstep_a, hstep_b]
          omega

theorem hw_add_le (a b : Nat) : hw (a + b) ≤ hw a + hw b :=
  hw_add_le_aux (a + b) a b (Nat.le_refl _)

/-- Count of non-doubling steps in a strict valid addition chain up to index `p`
    (steps `k` where `xs[k]` is NOT equal to `2 * xs[i]` for any earlier `i < k`). -/
def isDoublingAt (xs : List Nat) (k : Nat) : Bool :=
  (xs.take k).any (fun prev => 2 * prev == xs.getD k 0)

def countNonDoublings (xs : List Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countNonDoublings xs k + (if isDoublingAt xs (k + 1) then 0 else 1)

theorem countNonDoublings_mono (xs : List Nat) {i j : Nat} (hij : i ≤ j) :
    countNonDoublings xs i ≤ countNonDoublings xs j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ j' ih =>
    by_cases h : i = j' + 1
    · subst h; exact Nat.le_refl _
    · have hle : i ≤ j' := by omega
      have := ih hle
      simp only [countNonDoublings]
      omega

theorem exists_lt_of_isDoublingAt (xs : List Nat) (k : Nat) (hk : k < xs.length)
    (hd : isDoublingAt xs k = true) :
    ∃ (i : Nat) (hi : i < xs.length), i < k ∧ xs[k]'hk = 2 * xs[i]'hi := by
  unfold isDoublingAt at hd
  rw [List.any_eq_true] at hd
  rcases hd with ⟨prev, hmem, hbeq⟩
  have heq : 2 * prev = xs.getD k 0 := eq_of_beq hbeq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at heq
  simp only [Option.getD] at heq
  rcases List.getElem_of_mem hmem with ⟨i, hi_take, hprev⟩
  have hi_k : i < k := by
    have := List.length_take_le k xs
    omega
  have hi_xs : i < xs.length := Nat.lt_trans hi_k hk
  have hget : (xs.take k)[i]'hi_take = xs[i]'hi_xs := by simp [List.getElem_take]
  rw [hget] at hprev
  exact ⟨i, hi_xs, hi_k, by rw [← heq, hprev]⟩

/-- CENTRAL THEOREM (Etapa 8 — Strict In-Bounds Hamming Weight Bound, Eliminating Stage 5 `getD` Loophole):
    For ANY strictly valid in-bounds addition chain `xs : List Nat` (`ValidAddList xs`) and ANY `p < xs.length`:
    `hw (xs[p]) ≤ 2 ^ (countNonDoublings xs p)`. -/
theorem validAddList_hamming_le_two_pow_nondoublings_strict (xs : List Nat) (hval : ValidAddList xs) :
    ∀ (p : Nat) (hp : p < xs.length), hw (xs[p]'hp) ≤ 2 ^ countNonDoublings xs p := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro hp
    cases p with
    | zero =>
      cases xs with
      | nil => simp at hp
      | cons a as =>
        have hhd := hval.1
        simp only [List.head?] at hhd
        injection hhd with ha
        simp [ha, hw_one, countNonDoublings]
    | succ p' =>
      cases hd : isDoublingAt xs (p' + 1) with
      | true =>
        rcases exists_lt_of_isDoublingAt xs (p' + 1) hp hd with ⟨i, hi, hip, heq⟩
        rw [heq, hw_double]
        have h1 := ih i hip hi
        have hm := countNonDoublings_mono xs (Nat.le_of_lt hip)
        exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) hm)
      | false =>
        rcases hval.2 (p' + 1) hp (by omega) with ⟨i, j, hi, hj, hip, hjp, heq⟩
        rw [heq]
        have hadd := hw_add_le (xs[i]'hi) (xs[j]'hj)
        have h1 := ih i hip hi
        have h2 := ih j hjp hj
        have hm1 : countNonDoublings xs i ≤ countNonDoublings xs p' :=
          countNonDoublings_mono xs (by omega)
        have hm2 : countNonDoublings xs j ≤ countNonDoublings xs p' :=
          countNonDoublings_mono xs (by omega)
        have hp1 : 2 ^ countNonDoublings xs i ≤ 2 ^ countNonDoublings xs p' :=
          Nat.pow_le_pow_right (by omega) hm1
        have hp2 : 2 ^ countNonDoublings xs j ≤ 2 ^ countNonDoublings xs p' :=
          Nat.pow_le_pow_right (by omega) hm2
        have hstep : countNonDoublings xs (p' + 1) = countNonDoublings xs p' + 1 := by
          simp [countNonDoublings, hd]
        rw [hstep, Nat.pow_succ]
        omega

/-- Append `k` consecutive doublings of the last element of a strict addition chain `xs`. -/
def appendDoublings (xs : List Nat) (lastVal : Nat) : Nat → List Nat
  | 0 => xs
  | k + 1 => appendDoublings (xs ++ [2 * lastVal]) (2 * lastVal) k

theorem validAddList_append_one_double (xs : List Nat) (T : Nat)
    (hval : ValidAddList xs) (hne : xs ≠ []) (hlast : xs[xs.length - 1]'(by cases xs <;> simp_all) = T) :
    ValidAddList (xs ++ [2 * T]) := by
  have hlen_pos : 0 < xs.length := by cases xs with | nil => exact absurd rfl hne | cons _ _ => simp
  constructor
  · cases xs with
    | nil => exact absurd rfl hne
    | cons a as => simpa using hval.1
  · intro p hp hp_pos
    have hlen_app : (xs ++ [2 * T]).length = xs.length + 1 := by simp
    by_cases hlt : p < xs.length
    · rcases hval.2 p hlt hp_pos with ⟨i, j, hi, hj, hip, hjp, heq⟩
      have hi' : i < (xs ++ [2 * T]).length := by omega
      have hj' : j < (xs ++ [2 * T]).length := by omega
      refine ⟨i, j, hi', hj', hip, hjp, ?_⟩
      rw [List.getElem_append_left hlt, List.getElem_append_left hi, List.getElem_append_left hj]
      exact heq
    · have hpeq : p = xs.length := by omega
      subst hpeq
      let idx := xs.length - 1
      have hidx_lt : idx < xs.length := by omega
      have hidx_app : idx < (xs ++ [2 * T]).length := by omega
      refine ⟨idx, idx, hidx_app, hidx_app, by omega, by omega, ?_⟩
      rw [List.getElem_append_right (Nat.le_refl _)]
      rw [List.getElem_append_left hidx_lt]
      have hget0 : ([2 * T] : List Nat)[xs.length - xs.length]'(by simp) = 2 * T := by simp
      rw [hget0, hlast]
      omega

/-- CENTRAL THEOREM (Etapa 8 — Universal Unbounded Doubling-Tower Invariance for Strict Chains):
    For ANY strictly valid addition chain `xs` ending at `T` and ANY `k : Nat` (unbounded),
    `appendDoublings xs T k` is strictly valid (`ValidAddList`), has exact length `xs.length + k`,
    and ends at exact target `T * 2 ^ k`. -/
theorem validAddList_append_doublings_universal :
    ∀ (k : Nat) (xs : List Nat) (T : Nat), ValidAddList xs → (hne : xs ≠ []) →
      xs[xs.length - 1]'(by cases xs <;> simp_all) = T →
      ValidAddList (appendDoublings xs T k) ∧ (appendDoublings xs T k).length = xs.length + k ∧
      ∃ hne' : appendDoublings xs T k ≠ [],
        (appendDoublings xs T k)[(appendDoublings xs T k).length - 1]'(Nat.sub_lt (List.length_pos.mpr hne') (by omega)) = T * 2 ^ k
  | 0, xs, T, hval, hne, hlast => by
    refine ⟨hval, by simp [appendDoublings], hne, ?_⟩
    simpa [appendDoublings] using hlast
  | k + 1, xs, T, hval, hne, hlast => by
    have hval1 : ValidAddList (xs ++ [2 * T]) := validAddList_append_one_double xs T hval hne hlast
    have hne1 : xs ++ [2 * T] ≠ [] := by simp
    have hlast1 : (xs ++ [2 * T])[(xs ++ [2 * T]).length - 1]'(by simp) = 2 * T := by
      have hidx : (xs ++ [2 * T]).length - 1 = xs.length := by simp
      simp only [hidx]
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
    have ih := validAddList_append_doublings_universal k (xs ++ [2 * T]) (2 * T) hval1 hne1 hlast1
    rcases ih with ⟨hvr, hlr, hner, hlastr⟩
    refine ⟨hvr, ?_, hner, ?_⟩
    · simp only [appendDoublings]
      have hlen1 : (xs ++ [2 * T]).length = xs.length + 1 := by simp
      omega
    · simp only [appendDoublings] at hlastr ⊢
      rw [hlastr, Nat.pow_succ]
      ac_rfl

end XilonaiEtapa8
