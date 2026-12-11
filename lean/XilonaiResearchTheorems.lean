-- XILONAI — Formalizarea Universală în Lean 4.14.0 a Teoremelor de Cercetare (Stage 5)
-- Toate teoremele sunt cuantificate universal peste structuri arbitrare, compilate nativ fără axiome adăugate.

namespace XilonaiResearch

-- ============================================================================
-- 1. TEOREMA STRUCTURALĂ UNIVERSALĂ PENTRU LANȚURI DE ADUNARE ARBITRARE
--    ∀ lanț valid (nu doar lanțuri stea), H(x) ≤ 2 ^ (pași_nondublare)
-- ============================================================================

def hw (n : Nat) : Nat :=
  if h : n = 0 then 0
  else
    have _ : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    n % 2 + hw (n / 2)
termination_by n

theorem hw_zero : hw 0 = 0 := by
  unfold hw
  rfl

theorem hw_unfold (n : Nat) (h : n ≠ 0) : hw n = n % 2 + hw (n / 2) := by
  conv => lhs; unfold hw
  simp [h]

theorem hw_double (n : Nat) : hw (2 * n) = hw n := by
  by_cases h : n = 0
  · subst h; simp [hw_zero]
  · have h2 : 2 * n ≠ 0 := by omega
    rw [hw_unfold (2 * n) h2]
    have hm : (2 * n) % 2 = 0 := by omega
    have hd : (2 * n) / 2 = n := by omega
    rw [hm, hd]; omega

theorem hw_double_succ (n : Nat) : hw (2 * n + 1) = hw n + 1 := by
  have h1 : 2 * n + 1 ≠ 0 := by omega
  rw [hw_unfold (2 * n + 1) h1]
  have hm : (2 * n + 1) % 2 = 1 := by omega
  have hd : (2 * n + 1) / 2 = n := by omega
  rw [hm, hd]; omega

theorem hw_one : hw 1 = 1 := by
  have h1 : (1 : Nat) = 2 * 0 + 1 := rfl
  rw [h1, hw_double_succ, hw_zero]

theorem hw_bit_decomp (n : Nat) : hw n = hw (n / 2) + n % 2 := by
  have hmod : n = 2 * (n / 2) + n % 2 := by omega
  conv => lhs; rw [hmod]
  by_cases hp : n % 2 = 0
  · rw [hp, Nat.add_zero, hw_double, Nat.add_zero]
  · have hp1 : n % 2 = 1 := by omega
    rw [hp1, hw_double_succ]

def kCarries (x y c : Nat) : Nat :=
  if h : x = 0 ∧ y = 0 then 0
  else
    have _ : x / 2 + y / 2 < x + y := by omega
    let nextC := (x % 2 + y % 2 + c) / 2
    nextC + kCarries (x / 2) (y / 2) nextC
termination_by x + y

theorem kCarries_zero (c : Nat) : kCarries 0 0 c = 0 := by
  unfold kCarries
  simp

theorem kCarries_step (x y c : Nat) (h : ¬(x = 0 ∧ y = 0)) :
    kCarries x y c = (x % 2 + y % 2 + c) / 2 + kCarries (x / 2) (y / 2) ((x % 2 + y % 2 + c) / 2) := by
  conv => lhs; unfold kCarries
  simp [h]

theorem kummer_carry_aux (n : Nat) :
    ∀ x y c : Nat, x + y ≤ n → c ≤ 1 →
      hw (x + y + c) + kCarries x y c = hw x + hw y + c := by
  induction n with
  | zero =>
    intro x y c hle hc
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst hx hy
    rw [kCarries_zero, hw_zero]
    cases c with
    | zero => simp [hw_zero]
    | succ c' =>
      have hc0 : c' = 0 := by omega
      subst hc0
      have h1 : 0 + 0 + 1 = 1 := rfl
      rw [h1, hw_one]
  | succ k ih =>
    intro x y c hle hc
    by_cases hxy0 : x = 0 ∧ y = 0
    · obtain ⟨hx, hy⟩ := hxy0
      subst hx hy
      rw [kCarries_zero, hw_zero]
      cases c with
      | zero => simp [hw_zero]
      | succ c' =>
        have hc0 : c' = 0 := by omega
        subst hc0
        have h1 : 0 + 0 + 1 = 1 := rfl
        rw [h1, hw_one]
    · have hsub : x / 2 + y / 2 ≤ k := by omega
      let nextC := (x % 2 + y % 2 + c) / 2
      have hnextC : nextC ≤ 1 := by dsimp [nextC]; omega
      have ihApp := ih (x / 2) (y / 2) nextC hsub hnextC
      dsimp [nextC] at ihApp
      have hcarry := kCarries_step x y c hxy0
      have hdivSum : (x + y + c) / 2 = x / 2 + y / 2 + nextC := by dsimp [nextC]; omega
      have hwSum : hw (x + y + c) = hw (x / 2 + y / 2 + nextC) + (x + y + c) % 2 := by
        rw [hw_bit_decomp (x + y + c), hdivSum]
      have hwX : hw x = hw (x / 2) + x % 2 := hw_bit_decomp x
      have hwY : hw y = hw (y / 2) + y % 2 := hw_bit_decomp y
      have hbitRel : (x + y + c) % 2 + 2 * nextC = x % 2 + y % 2 + c := by dsimp [nextC]; omega
      rw [hcarry, hwSum, hwX, hwY]
      dsimp [nextC]
      omega

theorem hw_add_subadd (x y : Nat) : hw (x + y) ≤ hw x + hw y := by
  have hk := kummer_carry_aux (x + y) x y 0 (Nat.le_refl _) (by decide)
  simp only [Nat.add_zero] at hk
  omega

def nonDoublingSteps : List (Nat × Nat) → Nat
  | [] => 0
  | (i, j) :: rest => (if i = j then 0 else 1) + nonDoublingSteps rest

def runChainRev (steps : List (Nat × Nat)) : List Nat :=
  steps.foldl
    (fun acc (ij : Nat × Nat) =>
      let a := acc.getD ij.1 0
      let b := acc.getD ij.2 0
      (a + b) :: acc)
    [1]

theorem getD_mem_bound {acc : List Nat} {M : Nat} (hM : ∀ z ∈ acc, hw z ≤ M) (idx : Nat) :
    hw (acc.getD idx 0) ≤ M := by
  induction acc generalizing idx with
  | nil =>
    simp [hw_zero]
  | cons hd tl ih =>
    cases idx with
    | zero =>
      exact hM hd (by simp)
    | succ k =>
      exact ih (fun z hz => hM z (by simp [hz])) k

theorem foldl_chain_bound (steps : List (Nat × Nat)) (acc : List Nat) (M : Nat)
    (hacc : ∀ z ∈ acc, hw z ≤ M) :
    ∀ z ∈ steps.foldl
      (fun st (ij : Nat × Nat) => (st.getD ij.1 0 + st.getD ij.2 0) :: st) acc,
      hw z ≤ M * 2 ^ (nonDoublingSteps steps) := by
  induction steps generalizing acc M with
  | nil =>
    intro z hz
    simpa [nonDoublingSteps] using hacc z hz
  | cons hd tl ih =>
    rcases hd with ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      have hnext : ∀ z ∈ ((acc.getD i 0 + acc.getD i 0) :: acc), hw z ≤ M := by
        intro z hz
        rw [List.mem_cons] at hz
        rcases hz with rfl | htail
        · have h2 : acc.getD i 0 + acc.getD i 0 = 2 * acc.getD i 0 := by omega
          rw [h2, hw_double]
          exact getD_mem_bound hacc i
        · exact hacc z htail
      have hrec := ih ((acc.getD i 0 + acc.getD i 0) :: acc) M hnext
      simpa [nonDoublingSteps] using hrec
    · have hnext : ∀ z ∈ ((acc.getD i 0 + acc.getD j 0) :: acc), hw z ≤ 2 * M := by
        intro z hz
        rw [List.mem_cons] at hz
        rcases hz with rfl | htail
        · have hsub := hw_add_subadd (acc.getD i 0) (acc.getD j 0)
          have ha := getD_mem_bound hacc i
          have hb := getD_mem_bound hacc j
          omega
        · have hzm := hacc z htail
          omega
      have hrec := ih ((acc.getD i 0 + acc.getD j 0) :: acc) (2 * M) hnext
      have hexp : (2 * M) * 2 ^ nonDoublingSteps tl = M * 2 ^ (1 + nonDoublingSteps tl) := by
        rw [Nat.pow_add, Nat.pow_one]
        calc (2 * M) * 2 ^ nonDoublingSteps tl
            = 2 * (M * 2 ^ nonDoublingSteps tl) := by rw [Nat.mul_assoc]
          _ = M * (2 * 2 ^ nonDoublingSteps tl) := by rw [Nat.mul_left_comm]
      intro z hz
      have hz' := hrec z hz
      have hnd : nonDoublingSteps ((i, j) :: tl) = 1 + nonDoublingSteps tl := by
        simp [nonDoublingSteps, hij]
      rw [hnd, ← hexp]
      exact hz'

/-- Teorema Universală XILONAI: Pentru ORICE secvență de pași de adunare pornind de la 1
    (lanțuri stea sau ne-stea arbitrare), ponderea Hamming a fiecărui termen este mărginită
    superior de 2 ^ (numărul de pași care nu sunt dublări). -/
theorem validChain_hamming_le_two_pow_nondoublings (steps : List (Nat × Nat)) :
    ∀ x ∈ runChainRev steps, hw x ≤ 2 ^ (nonDoublingSteps steps) := by
  have hinit : ∀ z ∈ ([1] : List Nat), hw z ≤ 1 := by
    intro z hz
    rw [List.mem_singleton] at hz
    subst hz
    rw [hw_one]
    exact Nat.le_refl 1
  have hres := foldl_chain_bound steps [1] 1 hinit
  simpa [runChainRev] using hres

-- ============================================================================
-- 2. TEOREMA UNIVERSALĂ TSEITIN DE PARITATE IMPARĂ PE GRAFURI ARBITRARE
-- ============================================================================

def edgeContrib (w u v : Nat) (b : Bool) : Bool :=
  xor (if w = u then b else false) (if w = v then b else false)

def vertexParity (w : Nat) (edges : List (Nat × Nat × Bool)) : Bool :=
  edges.foldl (fun acc (e : Nat × Nat × Bool) => xor acc (edgeContrib w e.1 e.2.1 e.2.2)) false

def sumVertexParities (verts : List Nat) (edges : List (Nat × Nat × Bool)) : Bool :=
  verts.foldl (fun acc w => xor acc (vertexParity w edges)) false

theorem xor_bool_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_self_false (a : Bool) : xor a a = false := by
  cases a <;> rfl

theorem false_xor (b : Bool) : xor false b = b := by
  cases b <;> rfl

theorem foldl_xor_shift (f : α → Bool) (xs : List α) (init : Bool) :
    xs.foldl (fun acc x => xor acc (f x)) init = xor init (xs.foldl (fun acc x => xor acc (f x)) false) := by
  induction xs generalizing init with
  | nil => cases init <;> rfl
  | cons hd tl ih =>
    simp only [List.foldl]
    rw [ih (xor init (f hd)), ih (xor false (f hd)), false_xor, xor_bool_assoc]

theorem sum_single_edge_over_verts (verts : List Nat) (hnodup : verts.Nodup)
    (u v : Nat) (b : Bool) (huv : u ≠ v) (hu : u ∈ verts) (hv : v ∈ verts) :
    verts.foldl (fun acc w => xor acc (edgeContrib w u v b)) false = false := by
  induction verts with
  | nil => contradiction
  | cons w tl ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnot, htl⟩
    simp only [List.foldl]
    rw [foldl_xor_shift, false_xor]
    rw [List.mem_cons] at hu hv
    rcases hu with rfl | hu_tl
    · have hv_tl : v ∈ tl := by
        rcases hv with hvu | hvt
        · exact absurd hvu.symm huv
        · exact hvt
      have ht_sum : ∀ (xs : List Nat), xs.Nodup → u ∉ xs → v ∈ xs →
          xs.foldl (fun acc x => xor acc (edgeContrib x u v b)) false = b := by
        intro xs hxnd hux hvx
        induction xs with
        | nil => contradiction
        | cons z zs ihz =>
          rw [List.nodup_cons] at hxnd
          rcases hxnd with ⟨hznot, hzs⟩
          simp only [List.foldl]
          rw [foldl_xor_shift, false_xor]
          have hzu : z ≠ u := fun h => hux (by simp [h])
          by_cases hzv : z = v
          · subst hzv
            have hzero : ∀ (ys : List Nat), u ∉ ys → z ∉ ys →
                ys.foldl (fun acc x => xor acc (edgeContrib x u z b)) false = false := by
              intro ys huy hzy
              induction ys with
              | nil => rfl
              | cons p ps ihp =>
                simp only [List.foldl]
                rw [foldl_xor_shift, false_xor]
                have hpu : p ≠ u := fun h => huy (by simp [h])
                have hpz : p ≠ z := fun h => hzy (by simp [h])
                have hec : edgeContrib p u z b = false := by
                  unfold edgeContrib; simp [hpu, hpz]
                rw [hec, ihp (fun h => huy (by simp [h])) (fun h => hzy (by simp [h]))]; rfl
            rw [hzero zs (fun h => hux (by simp [h])) hznot]
            unfold edgeContrib
            simp [hzu]
          · have hvzs : v ∈ zs := by
              rw [List.mem_cons] at hvx
              rcases hvx with hve | hvz
              · exact absurd hve.symm hzv
              · exact hvz
            have hec : edgeContrib z u v b = false := by
              unfold edgeContrib; simp [hzu, hzv]
            rw [hec, ihz hzs (fun h => hux (by simp [h])) hvzs, false_xor]
      have htl_b := ht_sum tl htl hnot hv_tl
      have heu : edgeContrib u u v b = b := by
        unfold edgeContrib; simp [huv]
      rw [heu, htl_b, xor_self_false]
    · rcases hv with rfl | hv_tl
      · have ht_sum2 : ∀ (xs : List Nat), xs.Nodup → v ∉ xs → u ∈ xs →
            xs.foldl (fun acc x => xor acc (edgeContrib x u v b)) false = b := by
          intro xs hxnd hvx hux
          induction xs with
          | nil => contradiction
          | cons z zs ihz =>
            rw [List.nodup_cons] at hxnd
            rcases hxnd with ⟨hznot, hzs⟩
            simp only [List.foldl]
            rw [foldl_xor_shift, false_xor]
            have hzv : z ≠ v := fun h => hvx (by simp [h])
            by_cases hzu : z = u
            · subst hzu
              have hzero : ∀ (ys : List Nat), z ∉ ys → v ∉ ys →
                  ys.foldl (fun acc x => xor acc (edgeContrib x z v b)) false = false := by
                intro ys hzy hvy
                induction ys with
                | nil => rfl
                | cons p ps ihp =>
                  simp only [List.foldl]
                  rw [foldl_xor_shift, false_xor]
                  have hpz : p ≠ z := fun h => hzy (by simp [h])
                  have hpv : p ≠ v := fun h => hvy (by simp [h])
                  have hec : edgeContrib p z v b = false := by
                    unfold edgeContrib; simp [hpz, hpv]
                  rw [hec, ihp (fun h => hzy (by simp [h])) (fun h => hvy (by simp [h]))]; rfl
              rw [hzero zs hznot (fun h => hvx (by simp [h]))]
              unfold edgeContrib; simp [hzv]
            · have huzs : u ∈ zs := by
                rw [List.mem_cons] at hux
                rcases hux with hue | huz
                · exact absurd hue.symm hzu
                · exact huz
              have hec : edgeContrib z u v b = false := by
                unfold edgeContrib; simp [hzu, hzv]
              rw [hec, ihz hzs (fun h => hvx (by simp [h])) huzs, false_xor]
        have htl_b := ht_sum2 tl htl hnot hu_tl
        have hev : edgeContrib v u v b = b := by
          unfold edgeContrib; simp [huv.symm]
        rw [hev, htl_b, xor_self_false]
      · have hwu : w ≠ u := fun h => hnot (by simp [h, hu_tl])
        have hwv : w ≠ v := fun h => hnot (by simp [h, hv_tl])
        have hew : edgeContrib w u v b = false := by
          unfold edgeContrib; simp [hwu, hwv]
        rw [hew, ih htl hu_tl hv_tl]; rfl

theorem sumVertexParities_zero_of_graph (verts : List Nat) (hnodup : verts.Nodup)
    (edges : List (Nat × Nat × Bool))
    (hvalid : ∀ e ∈ edges, e.1 ≠ e.2.1 ∧ e.1 ∈ verts ∧ e.2.1 ∈ verts) :
    sumVertexParities verts edges = false := by
  induction edges with
  | nil =>
    have hfold_false : ∀ (vs : List Nat), vs.foldl (fun acc _ => xor acc false) false = false := by
      intro vs
      induction vs with
      | nil => rfl
      | cons _ tl ihv =>
        simp only [List.foldl, false_xor]
        exact ihv
    unfold sumVertexParities vertexParity
    exact hfold_false verts
  | cons hd tl ih =>
    have htl : sumVertexParities verts tl = false :=
      ih (fun e he => hvalid e (by simp [he]))
    have hhd := hvalid hd (by simp)
    have hsingle := sum_single_edge_over_verts verts hnodup hd.1 hd.2.1 hd.2.2 hhd.1 hhd.2.1 hhd.2.2
    have hsplit : ∀ (vs : List Nat) (acc : Bool),
        vs.foldl (fun a w => xor a (vertexParity w (hd :: tl))) acc =
        xor (vs.foldl (fun a w => xor a (edgeContrib w hd.1 hd.2.1 hd.2.2)) acc)
            (vs.foldl (fun a w => xor a (vertexParity w tl)) false) := by
      intro vs
      induction vs with
      | nil => intro acc; cases acc <;> rfl
      | cons w ws ihw =>
        intro acc
        simp only [List.foldl]
        have hvp : vertexParity w (hd :: tl) = xor (edgeContrib w hd.1 hd.2.1 hd.2.2) (vertexParity w tl) := by
          unfold vertexParity
          simp only [List.foldl]
          rw [foldl_xor_shift, false_xor]
        rw [hvp, ihw]
        rw [foldl_xor_shift (fun x => edgeContrib x hd.1 hd.2.1 hd.2.2) ws (xor acc (xor (edgeContrib w hd.1 hd.2.1 hd.2.2) (vertexParity w tl)))]
        rw [foldl_xor_shift (fun x => edgeContrib x hd.1 hd.2.1 hd.2.2) ws (xor acc (edgeContrib w hd.1 hd.2.1 hd.2.2))]
        rw [foldl_xor_shift (fun x => vertexParity x tl) ws (xor false (vertexParity w tl))]
        generalize (ws.foldl (fun a x => xor a (edgeContrib x hd.1 hd.2.1 hd.2.2)) false) = B
        generalize (ws.foldl (fun a x => xor a (vertexParity x tl)) false) = C
        cases acc <;> cases edgeContrib w hd.1 hd.2.1 hd.2.2 <;> cases vertexParity w tl <;> cases B <;> cases C <;> rfl
    unfold sumVertexParities
    rw [hsplit verts false]
    unfold sumVertexParities at htl
    rw [hsingle, htl]
    rfl

/-- Teorema Universală Tseitin (Proof Complexity): Pentru ORICE graf fără bucle `verts, edges`
    și ORICE vector de sarcini `charges : Nat → Bool` cu paritate totală impară (`true`),
    formula Tseitin nu are nicio atribuire booleană satisfăcătoare a muchiilor! -/
theorem tseitin_odd_charge_unsat_universal
    (verts : List Nat) (hnodup : verts.Nodup) (charges : Nat → Bool)
    (hodd : verts.foldl (fun acc w => xor acc (charges w)) false = true) :
    ¬ ∃ (edges : List (Nat × Nat × Bool)),
      (∀ e ∈ edges, e.1 ≠ e.2.1 ∧ e.1 ∈ verts ∧ e.2.1 ∈ verts) ∧
      (∀ w ∈ verts, vertexParity w edges = charges w) := by
  intro ⟨edges, hvalid, hsat⟩
  have hzero := sumVertexParities_zero_of_graph verts hnodup edges hvalid
  have heq : ∀ (vs : List Nat) (acc : Bool), (∀ w ∈ vs, vertexParity w edges = charges w) →
      vs.foldl (fun a w => xor a (vertexParity w edges)) acc =
      vs.foldl (fun a w => xor a (charges w)) acc := by
    intro vs
    induction vs with
    | nil => intro acc _; rfl
    | cons w ws ih =>
      intro acc hws
      simp only [List.foldl]
      rw [hws w (by simp)]
      exact ih _ (fun z hz => hws z (by simp [hz]))
  unfold sumVertexParities at hzero
  rw [heq verts false hsat] at hzero
  rw [hodd] at hzero
  contradiction

-- ============================================================================
-- 3. CUTTING PLANES RANK-1 CHVÁTAL–GOMORY SOUNDNESS (UNIVERSAL ÎN ℤ)
-- ============================================================================

theorem cg_rounding_sound_universal (d lhs rhs : Int) (hd : 0 < d) (hle : d * lhs ≤ rhs) :
    lhs ≤ rhs / d := by
  exact Int.le_ediv_of_mul_le hd (by rw [Int.mul_comm]; exact hle)

-- ============================================================================
-- 4. TEOREME PARAMETRICE UNIVERSALE PENTRU CONJECTURA ERDŐS–STRAUS (4/n = 1/x + 1/y + 1/z)
--    Demonstrate fără limită superioară pe k : Nat (eliminând clase întregi de resturi)
-- ============================================================================

theorem erdos_straus_mod4_eq2_universal (k : Nat) :
    4 * ((2 * k + 1) * (2 * k + 2)) =
    (4 * k + 2) * ((2 * k + 2) + (2 * k + 1) + 1) := by
  have h1 : 4 * k + 2 = 2 * (2 * k + 1) := by omega
  have h2 : (2 * k + 2) + (2 * k + 1) + 1 = 2 * (2 * k + 2) := by omega
  rw [h1, h2]
  calc 4 * ((2 * k + 1) * (2 * k + 2))
      = (2 * 2) * ((2 * k + 1) * (2 * k + 2)) := by rfl
    _ = 2 * (2 * ((2 * k + 1) * (2 * k + 2))) := by rw [Nat.mul_assoc]
    _ = 2 * ((2 * k + 1) * (2 * (2 * k + 2))) := by
          congr 1; rw [Nat.mul_left_comm]
    _ = (2 * (2 * k + 1)) * (2 * (2 * k + 2)) := by rw [Nat.mul_assoc]

theorem erdos_straus_mod8_eq5_universal (k : Nat) :
    4 * (2 * (k + 1) * (8 * k + 5)) =
    (8 * k + 5) * ((8 * k + 5) + 2 + 1) := by
  have h1 : (8 * k + 5) + 2 + 1 = 8 * (k + 1) := by omega
  rw [h1]
  calc 4 * (2 * (k + 1) * (8 * k + 5))
      = (4 * 2) * ((k + 1) * (8 * k + 5)) := by simp only [Nat.mul_assoc]
    _ = 8 * ((k + 1) * (8 * k + 5)) := by rfl
    _ = (8 * (k + 1)) * (8 * k + 5) := by rw [Nat.mul_assoc]
    _ = (8 * k + 5) * (8 * (k + 1)) := by rw [Nat.mul_comm]

theorem erdos_straus_mod24_eq17_universal (k : Nat) :
    4 * ((6 * k + 5) * (8 * k + 6) * (24 * k + 17)) =
    (24 * k + 17) * (
      (8 * k + 6) * (24 * k + 17) + (24 * k + 17) + 1
    ) := by
  have h1 : (24 * k + 17) + 1 = 3 * (8 * k + 6) := by omega
  have h2 : (24 * k + 17) + 3 = 4 * (6 * k + 5) := by omega
  calc 4 * ((6 * k + 5) * (8 * k + 6) * (24 * k + 17))
      = (4 * ((6 * k + 5) * (8 * k + 6))) * (24 * k + 17) := by simp only [Nat.mul_assoc]
    _ = (24 * k + 17) * (4 * ((6 * k + 5) * (8 * k + 6))) := by rw [Nat.mul_comm]
    _ = (24 * k + 17) * ((4 * (6 * k + 5)) * (8 * k + 6)) := by simp only [Nat.mul_assoc]
    _ = (24 * k + 17) * (((24 * k + 17) + 3) * (8 * k + 6)) := by rw [← h2]
    _ = (24 * k + 17) * ((24 * k + 17) * (8 * k + 6) + 3 * (8 * k + 6)) := by
          rw [Nat.add_mul (24 * k + 17) 3 (8 * k + 6)]
    _ = (24 * k + 17) * ((8 * k + 6) * (24 * k + 17) + ((24 * k + 17) + 1)) := by
          rw [Nat.mul_comm (24 * k + 17) (8 * k + 6), ← h1]
    _ = (24 * k + 17) * ((8 * k + 6) * (24 * k + 17) + (24 * k + 17) + 1) := by
          simp only [Nat.add_assoc]

end XilonaiResearch
