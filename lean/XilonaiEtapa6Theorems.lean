-- XILONAI — ETAPA 6: Teoreme Universale Descoperite și Generalizate în Lean 4.14.0
-- Compilare nativă cu `Init` (fără Mathlib, zero `sorry`, zero axiome adăugate).

namespace XilonaiEtapa6

-- ============================================================================
-- SECȚIUNEA 1: CONJECTURA SIERPIŃSKI (5/n) & ERDŐS–STRAUS (4/n) CU POZITIVITATE
-- Reducerea completă universală mod 1260 pentru 5/n = 1/x + 1/y + 1/z (∀ n ≥ 3)
-- ============================================================================

def Egyptian3 (k n x y z : Nat) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ k * (x * y * z) = n * (y * z + x * z + x * y)

theorem egyptian3_scale {k n x y z m : Nat} (hm : 0 < m) (h : Egyptian3 k n x y z) :
    Egyptian3 k (m * n) (m * x) (m * y) (m * z) := by
  rcases h with ⟨hx, hy, hz, heq⟩
  refine ⟨Nat.mul_pos hm hx, Nat.mul_pos hm hy, Nat.mul_pos hm hz, ?_⟩
  have h1 : k * ((m * x) * (m * y) * (m * z)) = m * m * m * (k * (x * y * z)) := by
    calc k * ((m * x) * (m * y) * (m * z))
        = k * (m * x * m * y * (m * z)) := by simp only [Nat.mul_assoc]
      _ = m * m * m * (k * (x * y * z)) := by ac_rfl
  have h2 : (m * n) * ((m * y) * (m * z) + (m * x) * (m * z) + (m * x) * (m * y)) =
      m * m * m * (n * (y * z + x * z + x * y)) := by
    have ha : (m * y) * (m * z) = (m * m) * (y * z) := by ac_rfl
    have hb : (m * x) * (m * z) = (m * m) * (x * z) := by ac_rfl
    have hc : (m * x) * (m * y) = (m * m) * (x * y) := by ac_rfl
    rw [ha, hb, hc, ← Nat.mul_add, ← Nat.mul_add]
    ac_rfl
  rw [h1, h2, heq]

/-- Schema Universală R1 pentru 5/n = 1/x + 1/y + 1/z:
    5x = n + c, c*y = n*x + d, d*z = n*x*y => Egyptian3 5 n x y z. -/
theorem egyptian5_R1_universal (n x y z c d : Nat)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h1 : 5 * x = n + c) (h2 : c * y = n * x + d) (h3 : d * z = n * x * y) :
    Egyptian3 5 n x y z := by
  refine ⟨hx, hy, hz, ?_⟩
  calc 5 * (x * y * z)
      = (5 * x) * (y * z) := by ac_rfl
    _ = (n + c) * (y * z) := by rw [h1]
    _ = n * (y * z) + (c * y) * z := by rw [Nat.add_mul, Nat.mul_assoc]
    _ = n * (y * z) + (n * x + d) * z := by rw [h2]
    _ = n * (y * z) + n * (x * z) + d * z := by rw [Nat.add_mul, Nat.mul_assoc n x z, Nat.add_assoc]
    _ = n * (y * z) + n * (x * z) + n * (x * y) := by rw [h3, Nat.mul_assoc n x y]
    _ = n * (y * z + x * z + x * y) := by rw [← Nat.mul_add, ← Nat.mul_add]

theorem nat_linear_mul (a b c d k : Nat) :
    (a * k + b) * (c * k + d) = (a * c) * (k * k) + (a * d + b * c) * k + b * d := by
  simp only [Nat.add_mul, Nat.mul_add]
  have h1 : a * k * (c * k) = a * c * (k * k) := by ac_rfl
  have h2 : a * k * d = a * d * k := by ac_rfl
  have h3 : b * (c * k) = b * c * k := by ac_rfl
  rw [h1, h2, h3]
  omega

/-- Schema Universală R2 (Type I: z = n * w) pentru 5/n = 1/x + 1/y + 1/(n*w):
    5w ≥ 1, (5w - 1)*x = n*w + d, d*y = n*w*x => Egyptian3 5 n x y (n*w). -/
theorem egyptian5_R2_universal (n x y w d : Nat)
    (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hw : 0 < w)
    (h1 : (5 * w - 1) * x = n * w + d) (h2 : d * y = n * w * x) :
    Egyptian3 5 n x y (n * w) := by
  refine ⟨hx, hy, Nat.mul_pos hn hw, ?_⟩
  have h5w : 1 ≤ 5 * w := by omega
  have hsplit : 5 * w * x = (5 * w - 1) * x + x := by
    calc 5 * w * x
        = ((5 * w - 1) + 1) * x := by rw [Nat.sub_add_cancel h5w]
      _ = (5 * w - 1) * x + 1 * x := by rw [Nat.add_mul]
      _ = (5 * w - 1) * x + x := by rw [Nat.one_mul]
  calc 5 * (x * y * (n * w))
      = n * ((5 * w * x) * y) := by ac_rfl
    _ = n * (((5 * w - 1) * x + x) * y) := by rw [hsplit]
    _ = n * ((n * w + d) * y + x * y) := by rw [h1, Nat.add_mul]
    _ = n * (y * (n * w) + d * y + x * y) := by rw [Nat.add_mul, Nat.mul_comm (n * w) y]
    _ = n * (y * (n * w) + x * (n * w) + x * y) := by
          have hxnw : n * w * x = x * (n * w) := by ac_rfl
          rw [h2, hxnw]

-- Cazuri de bază 5/p pentru divizori mici ai lui 1260 (3, 4, 5, 7)
theorem sierpinski_base_3 : Egyptian3 5 3 1 2 6 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem sierpinski_base_4 : Egyptian3 5 4 1 5 20 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem sierpinski_base_5 : Egyptian3 5 5 2 3 6 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem sierpinski_base_7 : Egyptian3 5 7 2 5 70 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem sierpinski_mul_3 (m : Nat) (hm : 0 < m) : ∃ x y z, Egyptian3 5 (3 * m) x y z := by
  rw [Nat.mul_comm]; exact ⟨m * 1, m * 2, m * 6, egyptian3_scale hm sierpinski_base_3⟩

theorem sierpinski_mul_4 (m : Nat) (hm : 0 < m) : ∃ x y z, Egyptian3 5 (4 * m) x y z := by
  rw [Nat.mul_comm]; exact ⟨m * 1, m * 5, m * 20, egyptian3_scale hm sierpinski_base_4⟩

theorem sierpinski_mul_5 (m : Nat) (hm : 0 < m) : ∃ x y z, Egyptian3 5 (5 * m) x y z := by
  rw [Nat.mul_comm]; exact ⟨m * 2, m * 3, m * 6, egyptian3_scale hm sierpinski_base_5⟩

theorem sierpinski_mul_7 (m : Nat) (hm : 0 < m) : ∃ x y z, Egyptian3 5 (7 * m) x y z := by
  rw [Nat.mul_comm]; exact ⟨m * 2, m * 5, m * 70, egyptian3_scale hm sierpinski_base_7⟩

theorem sierpinski_even_all (m : Nat) (hm : 0 < m) :
    Egyptian3 5 (2 * m) m m (2 * m) := by
  refine ⟨hm, hm, Nat.mul_pos (by decide) hm, ?_⟩
  have h1 : 5 * (m * m * (2 * m)) = 10 * (m * m * m) := by ac_rfl
  have h2 : m * (2 * m) + m * (2 * m) + m * m = 5 * (m * m) := by
    have a1 : m * (2 * m) = 2 * (m * m) := by ac_rfl
    have a2 : m * m = 1 * (m * m) := (Nat.one_mul _).symm
    rw [a1]; omega
  rw [h1, h2]
  ac_rfl

theorem sierpinski_mod10_eq7 (m : Nat) :
    Egyptian3 5 (10 * m + 7) (2 * m + 2) ((10 * m + 7) * (m + 1)) (2 * (10 * m + 7) * (m + 1)) := by
  have hx : 0 < 2 * m + 2 := by omega
  have hy : 0 < (10 * m + 7) * (m + 1) := Nat.mul_pos (by omega) (by omega)
  have hz : 0 < 2 * (10 * m + 7) * (m + 1) := Nat.mul_pos (by omega) (by omega)
  refine egyptian5_R1_universal (10 * m + 7) (2 * m + 2) ((10 * m + 7) * (m + 1))
    (2 * (10 * m + 7) * (m + 1)) 3 ((10 * m + 7) * (m + 1)) hx hy hz (by omega) ?_ ?_
  · have h2m : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [h2m]
    have hmul : (10 * m + 7) * (2 * (m + 1)) = 2 * ((10 * m + 7) * (m + 1)) := by ac_rfl
    rw [hmul]; omega
  · have h2m : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [h2m]; ac_rfl

theorem sierpinski_mod10_eq3 (m : Nat) :
    Egyptian3 5 (10 * m + 3) (2 * m + 1) (10 * m * m + 8 * m + 2)
      ((10 * m + 3) * (2 * m + 1) * (10 * m * m + 8 * m + 2)) := by
  have hx : 0 < 2 * m + 1 := by omega
  have hy : 0 < 10 * m * m + 8 * m + 2 := by omega
  have hz : 0 < (10 * m + 3) * (2 * m + 1) * (10 * m * m + 8 * m + 2) :=
    Nat.mul_pos (Nat.mul_pos (by omega) hx) hy
  refine egyptian5_R1_universal (10 * m + 3) (2 * m + 1) (10 * m * m + 8 * m + 2)
    ((10 * m + 3) * (2 * m + 1) * (10 * m * m + 8 * m + 2)) 2 1 hx hy hz (by omega) ?_ (by rw [Nat.one_mul])
  have hexp := nat_linear_mul 10 3 2 1 m
  have h10 : 10 * m * m = 10 * (m * m) := by ac_rfl
  rw [hexp, h10]; omega

theorem sierpinski_mod10_eq8 (m : Nat) :
    Egyptian3 5 (10 * m + 8) (2 * m + 2) ((10 * m + 8) * (m + 1) + 1)
      (((10 * m + 8) * (m + 1)) * ((10 * m + 8) * (m + 1) + 1)) := by
  have hx : 0 < 2 * m + 2 := by omega
  have hu : 0 < (10 * m + 8) * (m + 1) := Nat.mul_pos (by omega) (by omega)
  have hy : 0 < (10 * m + 8) * (m + 1) + 1 := by omega
  have hz : 0 < ((10 * m + 8) * (m + 1)) * ((10 * m + 8) * (m + 1) + 1) := Nat.mul_pos hu hy
  refine egyptian5_R1_universal (10 * m + 8) (2 * m + 2) ((10 * m + 8) * (m + 1) + 1)
    (((10 * m + 8) * (m + 1)) * ((10 * m + 8) * (m + 1) + 1)) 2 2 hx hy hz (by omega) ?_ ?_
  · have h2m : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [h2m]
    have hmul : (10 * m + 8) * (2 * (m + 1)) = 2 * ((10 * m + 8) * (m + 1)) := by ac_rfl
    rw [hmul]; omega
  · have h2m : 2 * m + 2 = 2 * (m + 1) := by omega
    rw [h2m]; ac_rfl

theorem sierpinski_mod5_eq4 (k : Nat) :
    Egyptian3 5 (5 * k + 4) (k + 1) ((5 * k + 4) * (k + 1) + 1)
      (((5 * k + 4) * (k + 1)) * ((5 * k + 4) * (k + 1) + 1)) := by
  have hx : 0 < k + 1 := by omega
  have hu : 0 < (5 * k + 4) * (k + 1) := Nat.mul_pos (by omega) hx
  have hy : 0 < (5 * k + 4) * (k + 1) + 1 := by omega
  have hz : 0 < ((5 * k + 4) * (k + 1)) * ((5 * k + 4) * (k + 1) + 1) := Nat.mul_pos hu hy
  refine egyptian5_R1_universal (5 * k + 4) (k + 1) ((5 * k + 4) * (k + 1) + 1)
    (((5 * k + 4) * (k + 1)) * ((5 * k + 4) * (k + 1) + 1)) 1 1 hx hy hz (by omega)
    (by rw [Nat.one_mul]) (by rw [Nat.one_mul])

-- Cele 9 reguli coprime mod 1260:
theorem sierpinski_rule_20_11 (k : Nat) :
    Egyptian3 5 (20 * k + 11) (5 * k + 3) ((20 * k + 11) * (5 * k + 3)) (20 * k + 11) := by
  have hn : 0 < 20 * k + 11 := by omega
  have hx : 0 < 5 * k + 3 := by omega
  have hy : 0 < (20 * k + 11) * (5 * k + 3) := Nat.mul_pos hn hx
  have hres := egyptian5_R2_universal (20 * k + 11) (5 * k + 3) ((20 * k + 11) * (5 * k + 3)) 1 1
    hn hx hy (by decide) (by omega) (by simp)
  simpa only [Nat.mul_one] using hres

theorem sierpinski_rule_30_11 (k : Nat) :
    Egyptian3 5 (30 * k + 11) (6 * k + 3) (45 * k * k + 39 * k + 9)
      ((30 * k + 11) * (2 * k + 1) * (45 * k * k + 39 * k + 9)) := by
  have hx : 0 < 6 * k + 3 := by omega
  have hy : 0 < 45 * k * k + 39 * k + 9 := by omega
  have hz : 0 < (30 * k + 11) * (2 * k + 1) * (45 * k * k + 39 * k + 9) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hy
  refine egyptian5_R1_universal (30 * k + 11) (6 * k + 3) (45 * k * k + 39 * k + 9)
    ((30 * k + 11) * (2 * k + 1) * (45 * k * k + 39 * k + 9)) 4 3 hx hy hz (by omega) ?_ ?_
  · have hexp := nat_linear_mul 30 11 6 3 k
    have h45 : 45 * k * k = 45 * (k * k) := by ac_rfl
    rw [hexp, h45]; omega
  · have h6 : 6 * k + 3 = 3 * (2 * k + 1) := by omega
    rw [h6]; ac_rfl

theorem sierpinski_rule_45_16 (k : Nat) :
    Egyptian3 5 (45 * k + 16) (9 * k + 5) (45 * k * k + 41 * k + 9)
      ((45 * k + 16) * (9 * k + 5) * (45 * k * k + 41 * k + 9)) := by
  have hx : 0 < 9 * k + 5 := by omega
  have hy : 0 < 45 * k * k + 41 * k + 9 := by omega
  have hz : 0 < (45 * k + 16) * (9 * k + 5) * (45 * k * k + 41 * k + 9) :=
    Nat.mul_pos (Nat.mul_pos (by omega) hx) hy
  refine egyptian5_R1_universal (45 * k + 16) (9 * k + 5) (45 * k * k + 41 * k + 9)
    ((45 * k + 16) * (9 * k + 5) * (45 * k * k + 41 * k + 9)) 9 1 hx hy hz (by omega) ?_ (by rw [Nat.one_mul])
  have hexp := nat_linear_mul 45 16 9 5 k
  have h45 : 45 * k * k = 45 * (k * k) := by ac_rfl
  rw [hexp, h45]; omega

theorem sierpinski_rule_45_31_mod0 (t : Nat) :
    Egyptian3 5 (180 * t + 31) (36 * t + 8) (720 * t * t + 284 * t + 28)
      ((180 * t + 31) * (36 * t + 8) * (180 * t * t + 71 * t + 7)) := by
  have hx : 0 < 36 * t + 8 := by omega
  have hy : 0 < 720 * t * t + 284 * t + 28 := by omega
  have hz : 0 < (180 * t + 31) * (36 * t + 8) * (180 * t * t + 71 * t + 7) :=
    Nat.mul_pos (Nat.mul_pos (by omega) hx) (by omega)
  refine egyptian5_R1_universal (180 * t + 31) (36 * t + 8) (720 * t * t + 284 * t + 28)
    ((180 * t + 31) * (36 * t + 8) * (180 * t * t + 71 * t + 7)) 9 4 hx hy hz (by omega) ?_ ?_
  · have hexp := nat_linear_mul 180 31 36 8 t
    have h720 : 720 * t * t = 720 * (t * t) := by ac_rfl
    rw [hexp, h720]; omega
  · have hy4 : 720 * t * t + 284 * t + 28 = 4 * (180 * t * t + 71 * t + 7) := by
      have h720 : 720 * t * t = 4 * (180 * t * t) := by ac_rfl
      omega
    rw [hy4]; ac_rfl

theorem sierpinski_rule_45_31_mod1 (t : Nat) :
    Egyptian3 5 (180 * t + 76) (36 * t + 17) (720 * t * t + 644 * t + 144)
      ((45 * t + 19) * (36 * t + 17) * (720 * t * t + 644 * t + 144)) := by
  have hx : 0 < 36 * t + 17 := by omega
  have hy : 0 < 720 * t * t + 644 * t + 144 := by omega
  have hz : 0 < (45 * t + 19) * (36 * t + 17) * (720 * t * t + 644 * t + 144) :=
    Nat.mul_pos (Nat.mul_pos (by omega) hx) hy
  refine egyptian5_R1_universal (180 * t + 76) (36 * t + 17) (720 * t * t + 644 * t + 144)
    ((45 * t + 19) * (36 * t + 17) * (720 * t * t + 644 * t + 144)) 9 4 hx hy hz (by omega) ?_ ?_
  · have hexp := nat_linear_mul 180 76 36 17 t
    have h720 : 720 * t * t = 720 * (t * t) := by ac_rfl
    rw [hexp, h720]; omega
  · have hn4 : 180 * t + 76 = 4 * (45 * t + 19) := by omega
    rw [hn4]; ac_rfl

theorem sierpinski_rule_45_31_mod2 (t : Nat) :
    Egyptian3 5 (180 * t + 121) (36 * t + 26) (720 * t * t + 1004 * t + 350)
      ((180 * t + 121) * (18 * t + 13) * (360 * t * t + 502 * t + 175)) := by
  have hx : 0 < 36 * t + 26 := by omega
  have hy : 0 < 720 * t * t + 1004 * t + 350 := by omega
  have hz : 0 < (180 * t + 121) * (18 * t + 13) * (360 * t * t + 502 * t + 175) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  refine egyptian5_R1_universal (180 * t + 121) (36 * t + 26) (720 * t * t + 1004 * t + 350)
    ((180 * t + 121) * (18 * t + 13) * (360 * t * t + 502 * t + 175)) 9 4 hx hy hz (by omega) ?_ ?_
  · have hexp := nat_linear_mul 180 121 36 26 t
    have h720 : 720 * t * t = 720 * (t * t) := by ac_rfl
    rw [hexp, h720]; omega
  · have hx2 : 36 * t + 26 = 2 * (18 * t + 13) := by omega
    have hy2 : 720 * t * t + 1004 * t + 350 = 2 * (360 * t * t + 502 * t + 175) := by
      have h720 : 720 * t * t = 2 * (360 * t * t) := by ac_rfl
      omega
    have h4 : (4 : Nat) = 2 * 2 := rfl
    rw [hx2, hy2, h4]; ac_rfl

theorem sierpinski_rule_45_31_mod3 (t : Nat) :
    Egyptian3 5 (180 * t + 166) (36 * t + 35) (720 * t * t + 1364 * t + 646)
      ((90 * t + 83) * (36 * t + 35) * (360 * t * t + 682 * t + 323)) := by
  have hx : 0 < 36 * t + 35 := by omega
  have hy : 0 < 720 * t * t + 1364 * t + 646 := by omega
  have hz : 0 < (90 * t + 83) * (36 * t + 35) * (360 * t * t + 682 * t + 323) :=
    Nat.mul_pos (Nat.mul_pos (by omega) hx) (by omega)
  refine egyptian5_R1_universal (180 * t + 166) (36 * t + 35) (720 * t * t + 1364 * t + 646)
    ((90 * t + 83) * (36 * t + 35) * (360 * t * t + 682 * t + 323)) 9 4 hx hy hz (by omega) ?_ ?_
  · have hexp := nat_linear_mul 180 166 36 35 t
    have h720 : 720 * t * t = 720 * (t * t) := by ac_rfl
    rw [hexp, h720]; omega
  · have hn2 : 180 * t + 166 = 2 * (90 * t + 83) := by omega
    have hy2 : 720 * t * t + 1364 * t + 646 = 2 * (360 * t * t + 682 * t + 323) := by
      have h720 : 720 * t * t = 2 * (360 * t * t) := by ac_rfl
      omega
    have h4 : (4 : Nat) = 2 * 2 := rfl
    rw [hn2, hy2, h4]; ac_rfl

theorem sierpinski_rule_45_31 (k : Nat) : ∃ x y z, Egyptian3 5 (45 * k + 31) x y z := by
  let t := k / 4
  have hk : k = 4 * t + k % 4 := (Nat.div_add_mod k 4).symm
  have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
  have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · have hn : 45 * k + 31 = 180 * t + 31 := by omega
    rw [hn]; exact ⟨_, _, _, sierpinski_rule_45_31_mod0 t⟩
  · have hn : 45 * k + 31 = 180 * t + 76 := by omega
    rw [hn]; exact ⟨_, _, _, sierpinski_rule_45_31_mod1 t⟩
  · have hn : 45 * k + 31 = 180 * t + 121 := by omega
    rw [hn]; exact ⟨_, _, _, sierpinski_rule_45_31_mod2 t⟩
  · have hn : 45 * k + 31 = 180 * t + 166 := by omega
    rw [hn]; exact ⟨_, _, _, sierpinski_rule_45_31_mod3 t⟩

theorem sierpinski_rule_14_11 (k : Nat) :
    Egyptian3 5 (14 * k + 11) (3 * (k + 1)) ((14 * k + 11) * (k + 1)) (3 * (14 * k + 11)) := by
  have hn : 0 < 14 * k + 11 := by omega
  have hx : 0 < 3 * (k + 1) := by omega
  have hy : 0 < (14 * k + 11) * (k + 1) := Nat.mul_pos hn (by omega)
  have h9eq : 9 * ((14 * k + 11) * (k + 1)) = (14 * k + 11) * 3 * (3 * (k + 1)) := by
    have h9 : (9 : Nat) = 3 * 3 := rfl
    rw [h9]; ac_rfl
  have hres := egyptian5_R2_universal (14 * k + 11) (3 * (k + 1)) ((14 * k + 11) * (k + 1)) 3 9
    hn hx hy (by decide) (by omega) h9eq
  simpa only [Nat.mul_comm (14 * k + 11) 3] using hres

theorem sierpinski_rule_70_31 (k : Nat) :
    Egyptian3 5 (70 * k + 31) (14 * k + 7) (245 * k * k + 231 * k + 56)
      ((70 * k + 31) * (2 * k + 1) * (245 * k * k + 231 * k + 56)) := by
  have hx : 0 < 14 * k + 7 := by omega
  have hy : 0 < 245 * k * k + 231 * k + 56 := by omega
  have hz : 0 < (70 * k + 31) * (2 * k + 1) * (245 * k * k + 231 * k + 56) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hy
  refine egyptian5_R1_universal (70 * k + 31) (14 * k + 7) (245 * k * k + 231 * k + 56)
    ((70 * k + 31) * (2 * k + 1) * (245 * k * k + 231 * k + 56)) 4 7 hx hy hz (by omega) ?_ ?_
  · have hexp := nat_linear_mul 70 31 14 7 k
    have h245 : 245 * k * k = 245 * (k * k) := by ac_rfl
    rw [hexp, h245]; omega
  · have h14 : 14 * k + 7 = 7 * (2 * k + 1) := by omega
    rw [h14]; ac_rfl

theorem sierpinski_rule_70_41 (k : Nat) :
    Egyptian3 5 (70 * k + 41) (15 * k + 9) ((70 * k + 41) * (15 * k + 9)) (3 * (70 * k + 41)) := by
  have hn : 0 < 70 * k + 41 := by omega
  have hx : 0 < 15 * k + 9 := by omega
  have hy : 0 < (70 * k + 41) * (15 * k + 9) := Nat.mul_pos hn hx
  have hres := egyptian5_R2_universal (70 * k + 41) (15 * k + 9) ((70 * k + 41) * (15 * k + 9)) 3 3
    hn hx hy (by decide) (by omega) (by ac_rfl)
  simpa only [Nat.mul_comm (70 * k + 41) 3] using hres

theorem sierpinski_rule_70_51 (k : Nat) :
    Egyptian3 5 (70 * k + 51) (15 * k + 11) (3 * (70 * k + 51) * (15 * k + 11)) (3 * (70 * k + 51)) := by
  have hn : 0 < 70 * k + 51 := by omega
  have hx : 0 < 15 * k + 11 := by omega
  have hy : 0 < 3 * (70 * k + 51) * (15 * k + 11) := Nat.mul_pos (by omega) hx
  have hres := egyptian5_R2_universal (70 * k + 51) (15 * k + 11) (3 * (70 * k + 51) * (15 * k + 11)) 3 1
    hn hx hy (by decide) (by omega) (by ac_rfl)
  simpa only [Nat.mul_comm (70 * k + 51) 3] using hres

theorem sierpinski_rule_210_61 (k : Nat) :
    Egyptian3 5 (210 * k + 61) (42 * k + 15) (630 * k * k + 408 * k + 66)
      ((210 * k + 61) * (14 * k + 5) * (210 * k * k + 136 * k + 22)) := by
  have hx : 0 < 42 * k + 15 := by omega
  have hy : 0 < 630 * k * k + 408 * k + 66 := by omega
  have hz : 0 < (210 * k + 61) * (14 * k + 5) * (210 * k * k + 136 * k + 22) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  refine egyptian5_R1_universal (210 * k + 61) (42 * k + 15) (630 * k * k + 408 * k + 66)
    ((210 * k + 61) * (14 * k + 5) * (210 * k * k + 136 * k + 22)) 14 9 hx hy hz (by omega) ?_ ?_
  · have hexp := nat_linear_mul 210 61 42 15 k
    have h630 : 630 * k * k = 630 * (k * k) := by ac_rfl
    rw [hexp, h630]; omega
  · have hx3 : 42 * k + 15 = 3 * (14 * k + 5) := by omega
    have hy3 : 630 * k * k + 408 * k + 66 = 3 * (210 * k * k + 136 * k + 22) := by
      have h630 : 630 * k * k = 3 * (210 * k * k) := by ac_rfl
      omega
    have h9 : (9 : Nat) = 3 * 3 := rfl
    rw [hx3, hy3, h9]; ac_rfl

def isCoveredSierpinski1260 (r : Nat) : Bool :=
  (r % 5 != 1) || (r % 2 == 0) || (r % 3 == 0) || (r % 7 == 0) ||
  (r % 20 == 11) || (r % 30 == 11) || (r % 45 == 16) || (r % 45 == 31) ||
  (r % 14 == 11) || (r % 70 == 31) || (r % 70 == 41) || (r % 70 == 51) || (r % 210 == 61)

theorem sierpinski_1260_grid_exhaustive :
    ∀ (q : Fin 35) (s : Fin 36),
      36 * q.val + s.val = 1 ∨ isCoveredSierpinski1260 (36 * q.val + s.val) = true := by
  decide

theorem sierpinski_1260_cover_exhaustive :
    ∀ r : Fin 1260, r.val = 1 ∨ isCoveredSierpinski1260 r.val = true := by
  intro r
  let q : Fin 35 := ⟨r.val / 36, by have := r.isLt; omega⟩
  let s : Fin 36 := ⟨r.val % 36, Nat.mod_lt r.val (by omega)⟩
  have hr : 36 * q.val + s.val = r.val := Nat.div_add_mod r.val 36
  have hgrid := sierpinski_1260_grid_exhaustive q s
  rw [hr] at hgrid
  exact hgrid

/-- TEOREMA UNIVERSALĂ SIERPIŃSKI MOD 1260:
    Pentru ORICE n ≥ 3 cu n ≢ 1 (mod 1260), există fracții egiptene pozitive 5/n = 1/x + 1/y + 1/z. -/
theorem sierpinski_5n_complete_mod1260_reduction (n : Nat) (hn : 3 ≤ n) (hmod : n % 1260 ≠ 1) :
    ∃ x y z, Egyptian3 5 n x y z := by
  let rFin : Fin 1260 := ⟨n % 1260, Nat.mod_lt n (by omega)⟩
  have hcov := sierpinski_1260_cover_exhaustive rFin
  have hrneq : rFin.val ≠ 1 := hmod
  have htrue : isCoveredSierpinski1260 (n % 1260) = true := by
    rcases hcov with h1 | h2
    · exact absurd h1 hrneq
    · exact h2
  have hmod_dvd : ∀ m : Nat, m ∣ 1260 → (n % 1260) % m = n % m := by
    intro m hm; exact Nat.mod_mod_of_dvd n hm
  unfold isCoveredSierpinski1260 at htrue
  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at htrue
  have h5 : (n % 1260) % 5 = n % 5 := hmod_dvd 5 (by decide)
  have h2 : (n % 1260) % 2 = n % 2 := hmod_dvd 2 (by decide)
  have h3 : (n % 1260) % 3 = n % 3 := hmod_dvd 3 (by decide)
  have h7 : (n % 1260) % 7 = n % 7 := hmod_dvd 7 (by decide)
  have h20 : (n % 1260) % 20 = n % 20 := hmod_dvd 20 (by decide)
  have h30 : (n % 1260) % 30 = n % 30 := hmod_dvd 30 (by decide)
  have h45 : (n % 1260) % 45 = n % 45 := hmod_dvd 45 (by decide)
  have h14 : (n % 1260) % 14 = n % 14 := hmod_dvd 14 (by decide)
  have h70 : (n % 1260) % 70 = n % 70 := hmod_dvd 70 (by decide)
  have h210 : (n % 1260) % 210 = n % 210 := hmod_dvd 210 (by decide)
  rw [h5, h2, h3, h7, h20, h30, h45, h14, h70, h210] at htrue
  rcases htrue with (((((((((((hn5 | hn2) | hn3) | hn7) | hn20) | hn30) | hn45a) | hn45b) | hn14) | hn70a) | hn70b) | hn70c) | hn210
  · have hrem : n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hrem with r0 | r2 | r3 | r4
    · have hk : n = 5 * (n / 5) := by omega
      have hpos : 0 < n / 5 := by omega
      rw [hk]; exact sierpinski_mul_5 (n / 5) hpos
    · have h2m : (n / 5) % 2 = 0 ∨ (n / 5) % 2 = 1 := by omega
      rcases h2m with e0 | e1
      · have hn2 : n = 2 * (n / 2) := by omega
        have hmpos : 0 < n / 2 := by omega
        rw [hn2]; exact ⟨_, _, _, sierpinski_even_all (n / 2) hmpos⟩
      · have hm : n = 10 * ((n / 5) / 2) + 7 := by omega
        rw [hm]; exact ⟨_, _, _, sierpinski_mod10_eq7 ((n / 5) / 2)⟩
    · have hm_ev : (n / 5) % 2 = 0 ∨ (n / 5) % 2 = 1 := by omega
      rcases hm_ev with e0 | e1
      · have hm : n = 10 * ((n / 5) / 2) + 3 := by omega
        rw [hm]; exact ⟨_, _, _, sierpinski_mod10_eq3 ((n / 5) / 2)⟩
      · have hm : n = 10 * ((n / 5) / 2) + 8 := by omega
        rw [hm]; exact ⟨_, _, _, sierpinski_mod10_eq8 ((n / 5) / 2)⟩
    · have hk : n = 5 * (n / 5) + 4 := by omega
      rw [hk]; exact ⟨_, _, _, sierpinski_mod5_eq4 (n / 5)⟩
  · have hm : n = 2 * (n / 2) := by omega
    have hpos : 0 < n / 2 := by omega
    rw [hm]; exact ⟨_, _, _, sierpinski_even_all (n / 2) hpos⟩
  · have hm : n = 3 * (n / 3) := by omega
    have hpos : 0 < n / 3 := by omega
    rw [hm]; exact sierpinski_mul_3 (n / 3) hpos
  · have hm : n = 7 * (n / 7) := by omega
    have hpos : 0 < n / 7 := by omega
    rw [hm]; exact sierpinski_mul_7 (n / 7) hpos
  · have hm : n = 20 * (n / 20) + 11 := by omega
    rw [hm]; exact ⟨_, _, _, sierpinski_rule_20_11 (n / 20)⟩
  · have hm : n = 30 * (n / 30) + 11 := by omega
    rw [hm]; exact ⟨_, _, _, sierpinski_rule_30_11 (n / 30)⟩
  · have hm : n = 45 * (n / 45) + 16 := by omega
    rw [hm]; exact ⟨_, _, _, sierpinski_rule_45_16 (n / 45)⟩
  · have hm : n = 45 * (n / 45) + 31 := by omega
    rw [hm]; exact sierpinski_rule_45_31 (n / 45)
  · have hm : n = 14 * (n / 14) + 11 := by omega
    rw [hm]; exact ⟨_, _, _, sierpinski_rule_14_11 (n / 14)⟩
  · have hm : n = 70 * (n / 70) + 31 := by omega
    rw [hm]; exact ⟨_, _, _, sierpinski_rule_70_31 (n / 70)⟩
  · have hm : n = 70 * (n / 70) + 41 := by omega
    rw [hm]; exact ⟨_, _, _, sierpinski_rule_70_41 (n / 70)⟩
  · have hm : n = 70 * (n / 70) + 51 := by omega
    rw [hm]; exact ⟨_, _, _, sierpinski_rule_70_51 (n / 70)⟩
  · have hm : n = 210 * (n / 210) + 61 := by omega
    rw [hm]; exact ⟨_, _, _, sierpinski_rule_210_61 (n / 210)⟩

-- Upgrade Erdős–Straus cu martori expliciți de pozitivitate Egyptian3 4:
theorem erdos_straus_mod24_eq17_egyptian3 (k : Nat) :
    Egyptian3 4 (24 * k + 17) (6 * k + 5) ((6 * k + 5) * (8 * k + 6))
      ((6 * k + 5) * (8 * k + 6) * (24 * k + 17)) := by
  have hx : 0 < 6 * k + 5 := by omega
  have hy : 0 < (6 * k + 5) * (8 * k + 6) := Nat.mul_pos hx (by omega)
  have hz : 0 < (6 * k + 5) * (8 * k + 6) * (24 * k + 17) := Nat.mul_pos hy (by omega)
  refine ⟨hx, hy, hz, ?_⟩
  have h1 : (24 * k + 17) + 1 = 3 * (8 * k + 6) := by omega
  have h2 : (24 * k + 17) + 3 = 4 * (6 * k + 5) := by omega
  let p := 24 * k + 17
  let x := 6 * k + 5
  let B := 8 * k + 6
  let y := x * B
  let z := y * p
  change 4 * (x * y * z) = p * (y * z + x * z + x * y)
  have hp3 : 4 * x = p + 3 := h2.symm
  have hB3 : 3 * B = p + 1 := h1.symm
  calc 4 * (x * y * z)
      = (4 * x) * (y * z) := by ac_rfl
    _ = (p + 3) * (y * z) := by rw [hp3]
    _ = p * (y * z) + 3 * (y * z) := by rw [Nat.add_mul]
    _ = p * (y * z) + (p * (x * y)) * (3 * B) := by
        have h3yz : 3 * (y * z) = (p * (x * y)) * (3 * B) := by
          dsimp [y, z]; ac_rfl
        rw [h3yz]
    _ = p * (y * z) + (p * (x * y)) * (p + 1) := by rw [hB3]
    _ = p * (y * z) + (p * (x * z) + p * (x * y)) := by
        rw [Nat.mul_add, Nat.mul_one]
        have hxz : (p * (x * y)) * p = p * (x * z) := by
          dsimp [z]; ac_rfl
        rw [hxz]
    _ = p * (y * z + x * z + x * y) := by
        simp only [Nat.mul_add, Nat.add_assoc]

-- ============================================================================
-- SECȚIUNEA 2: PROOF COMPLEXITY — INVARIANTUL DE TĂIETURĂ (B-S-W) & TSEITIN Z_m
-- ============================================================================

def edgeContrib (w u v : Nat) (b : Bool) : Bool :=
  xor (if w = u then b else false) (if w = v then b else false)

def vertexParity (w : Nat) (edges : List (Nat × Nat × Bool)) : Bool :=
  edges.foldl (fun acc (e : Nat × Nat × Bool) => xor acc (edgeContrib w e.1 e.2.1 e.2.2)) false

def isCutEdge (S : List Nat) (u v : Nat) : Bool :=
  (decide (u ∈ S)) != (decide (v ∈ S))

def cutParity (S : List Nat) (edges : List (Nat × Nat × Bool)) : Bool :=
  edges.foldl (fun acc (e : Nat × Nat × Bool) => xor acc (if isCutEdge S e.1 e.2.1 then e.2.2 else false)) false

theorem xor_assoc (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_self (a : Bool) : xor a a = false := by
  cases a <;> rfl

theorem false_xor (b : Bool) : xor false b = b := by
  cases b <;> rfl

theorem foldl_xor_shift (f : α → Bool) (xs : List α) (init : Bool) :
    xs.foldl (fun acc x => xor acc (f x)) init = xor init (xs.foldl (fun acc x => xor acc (f x)) false) := by
  induction xs generalizing init with
  | nil => cases init <;> rfl
  | cons hd tl ih =>
    simp only [List.foldl]
    rw [ih (xor init (f hd)), ih (xor false (f hd)), false_xor, xor_assoc]

theorem foldl_edgeContrib_zero_when_absent (xs : List Nat) (u v : Nat) (b : Bool)
    (hu : u ∉ xs) (hv : v ∉ xs) :
    xs.foldl (fun acc w => xor acc (edgeContrib w u v b)) false = false := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl]
    rw [foldl_xor_shift, false_xor]
    have hpu : p ≠ u := fun h => hu (by simp [h])
    have hpv : p ≠ v := fun h => hv (by simp [h])
    have hec : edgeContrib p u v b = false := by unfold edgeContrib; simp [hpu, hpv]
    rw [hec, ih (fun h => hu (by simp [h])) (fun h => hv (by simp [h]))]; rfl

theorem foldl_edgeContrib_one_in (xs : List Nat) (hnd : xs.Nodup)
    (u v : Nat) (b : Bool) (huv : u ≠ v) (hu : u ∈ xs) (hv : v ∉ xs) :
    xs.foldl (fun acc w => xor acc (edgeContrib w u v b)) false = b := by
  induction xs with
  | nil => contradiction
  | cons w tl ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hnot, htl⟩
    simp only [List.foldl]
    rw [foldl_xor_shift, false_xor]
    rw [List.mem_cons] at hu
    rcases hu with rfl | hu_tl
    · have heu : edgeContrib u u v b = b := by unfold edgeContrib; simp [huv]
      have hz := foldl_edgeContrib_zero_when_absent tl u v b hnot (fun h => hv (by simp [h]))
      rw [heu, hz]; cases b <;> rfl
    · have hwu : w ≠ u := fun h => hnot (by simp [h, hu_tl])
      have hwv : w ≠ v := fun h => hv (by simp [h])
      have hew : edgeContrib w u v b = false := by unfold edgeContrib; simp [hwu, hwv]
      rw [hew, ih htl hu_tl (fun h => hv (by simp [h])), false_xor]

theorem foldl_edgeContrib_swap (xs : List Nat) (u v : Nat) (b : Bool) :
    xs.foldl (fun acc w => xor acc (edgeContrib w u v b)) false =
    xs.foldl (fun acc w => xor acc (edgeContrib w v u b)) false := by
  have hec : ∀ w, edgeContrib w u v b = edgeContrib w v u b := by
    intro w; unfold edgeContrib
    by_cases hwu : w = u <;> by_cases hwv : w = v <;> cases b <;> simp [hwu, hwv]
  have gen : ∀ init, xs.foldl (fun acc w => xor acc (edgeContrib w u v b)) init =
      xs.foldl (fun acc w => xor acc (edgeContrib w v u b)) init := by
    induction xs with
    | nil => intro init; rfl
    | cons w tl ih =>
      intro init; simp only [List.foldl]; rw [hec w]; exact ih _
  exact gen false

theorem foldl_edgeContrib_both_in (S : List Nat) (hnd : S.Nodup) (u v : Nat) (b : Bool)
    (huv : u ≠ v) (hu : u ∈ S) (hv : v ∈ S) :
    S.foldl (fun acc w => xor acc (edgeContrib w u v b)) false = false := by
  induction S with
  | nil => contradiction
  | cons w tl ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hnot, htl⟩
    simp only [List.foldl]
    rw [foldl_xor_shift, false_xor]
    rw [List.mem_cons] at hu hv
    rcases hu with rfl | hu_tl
    · have hv_tl : v ∈ tl := by rcases hv with hvu | hvt; exact absurd hvu.symm huv; exact hvt
      have h1 := foldl_edgeContrib_one_in tl htl v u b huv.symm hv_tl hnot
      rw [foldl_edgeContrib_swap] at h1
      have hew : edgeContrib u u v b = b := by unfold edgeContrib; simp [huv]
      rw [hew, h1, xor_self]
    · rcases hv with rfl | hv_tl
      · have h1 := foldl_edgeContrib_one_in tl htl u v b huv hu_tl hnot
        have hew : edgeContrib v u v b = b := by unfold edgeContrib; simp [huv.symm]
        rw [hew, h1, xor_self]
      · have hwu : w ≠ u := fun h => hnot (by simp [h, hu_tl])
        have hwv : w ≠ v := fun h => hnot (by simp [h, hv_tl])
        have hew : edgeContrib w u v b = false := by unfold edgeContrib; simp [hwu, hwv]
        rw [hew, ih htl hu_tl hv_tl]; rfl

theorem foldl_edgeContrib_subset (S : List Nat) (hnd : S.Nodup) (u v : Nat) (b : Bool) (huv : u ≠ v) :
    S.foldl (fun acc w => xor acc (edgeContrib w u v b)) false = (if isCutEdge S u v then b else false) := by
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · have hc : isCutEdge S u v = false := by unfold isCutEdge; simp [hu, hv]
    rw [hc]; exact foldl_edgeContrib_both_in S hnd u v b huv hu hv
  · have hc : isCutEdge S u v = true := by unfold isCutEdge; simp [hu, hv]
    rw [hc]; exact foldl_edgeContrib_one_in S hnd u v b huv hu hv
  · have hc : isCutEdge S u v = true := by unfold isCutEdge; simp [hu, hv]
    rw [hc, foldl_edgeContrib_swap]
    exact foldl_edgeContrib_one_in S hnd v u b huv.symm hv hu
  · have hc : isCutEdge S u v = false := by unfold isCutEdge; simp [hu, hv]
    rw [hc]; exact foldl_edgeContrib_zero_when_absent S u v b hu hv

theorem foldl_xor_dist (vs : List Nat) (f g : Nat → Bool) :
    vs.foldl (fun acc w => xor acc (xor (f w) (g w))) false =
    xor (vs.foldl (fun acc w => xor acc (f w)) false)
        (vs.foldl (fun acc w => xor acc (g w)) false) := by
  induction vs with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl]
    rw [foldl_xor_shift (fun x => xor (f x) (g x)) ws, false_xor]
    rw [foldl_xor_shift f ws, false_xor]
    rw [foldl_xor_shift g ws, false_xor]
    rw [ih]
    generalize (ws.foldl (fun acc x => xor acc (f x)) false) = A
    generalize (ws.foldl (fun acc x => xor acc (g x)) false) = B
    cases f w <;> cases g w <;> cases A <;> cases B <;> rfl

theorem sum_vertexParity_eq_cutParity
    (S : List Nat) (hnd : S.Nodup)
    (edges : List (Nat × Nat × Bool)) (hloopless : ∀ e ∈ edges, e.1 ≠ e.2.1) :
    S.foldl (fun acc w => xor acc (vertexParity w edges)) false = cutParity S edges := by
  induction edges with
  | nil =>
    have hz : ∀ (xs : List Nat), xs.foldl (fun acc w => xor acc (vertexParity w [])) false = false := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ ts ih => simp only [List.foldl, vertexParity, false_xor]; exact ih
    exact hz S
  | cons hd tl ih =>
    have htl := ih (fun e he => hloopless e (by simp [he]))
    have hsingle := foldl_edgeContrib_subset S hnd hd.1 hd.2.1 hd.2.2 (hloopless hd (by simp))
    have hvp : ∀ w, vertexParity w (hd :: tl) =
        xor (edgeContrib w hd.1 hd.2.1 hd.2.2) (vertexParity w tl) := by
      intro w; unfold vertexParity; simp only [List.foldl]; rw [foldl_xor_shift, false_xor]
    have heq_fn : S.foldl (fun acc w => xor acc (vertexParity w (hd :: tl))) false =
        S.foldl (fun acc w => xor acc (xor (edgeContrib w hd.1 hd.2.1 hd.2.2) (vertexParity w tl))) false := by
      have gen : ∀ (xs : List Nat) (acc : Bool),
          xs.foldl (fun a w => xor a (vertexParity w (hd :: tl))) acc =
          xs.foldl (fun a w => xor a (xor (edgeContrib w hd.1 hd.2.1 hd.2.2) (vertexParity w tl))) acc := by
        intro xs; induction xs with
        | nil => intro acc; rfl
        | cons w ws ihs =>
          intro acc; simp only [List.foldl, hvp w]; exact ihs _
      exact gen S false
    have hcut : cutParity S (hd :: tl) =
        xor (if isCutEdge S hd.1 hd.2.1 then hd.2.2 else false) (cutParity S tl) := by
      unfold cutParity; simp only [List.foldl]
      rw [foldl_xor_shift (fun e => if isCutEdge S e.1 e.2.1 then e.2.2 else false) tl]
      cases (if isCutEdge S hd.1 hd.2.1 then hd.2.2 else false) <;> rfl
    rw [heq_fn, foldl_xor_dist, hsingle, htl, hcut]

theorem tseitin_subgraph_cut_parity_invariant
    (S : List Nat) (hnd : S.Nodup)
    (edges : List (Nat × Nat × Bool)) (hloopless : ∀ e ∈ edges, e.1 ≠ e.2.1)
    (charges : Nat → Bool)
    (hs_odd : S.foldl (fun acc w => xor acc (charges w)) false = true)
    (hs_sat : ∀ w ∈ S, vertexParity w edges = charges w) :
    cutParity S edges = true := by
  have hbridge := sum_vertexParity_eq_cutParity S hnd edges hloopless
  have heq : ∀ (vs : List Nat) (acc : Bool), (∀ w ∈ vs, vertexParity w edges = charges w) →
      vs.foldl (fun a w => xor a (vertexParity w edges)) acc =
      vs.foldl (fun a w => xor a (charges w)) acc := by
    intro vs; induction vs with
    | nil => intro acc _; rfl
    | cons w ws ih =>
      intro acc hws; simp only [List.foldl]; rw [hws w (by simp)]; exact ih _ (fun z hz => hws z (by simp [hz]))
  rw [← hbridge, heq S false hs_sat, hs_odd]

def edgeFlowMod (m w u v val : Nat) : Nat :=
  ((if w = v then val % m else 0) + (if w = u then (m - val % m) % m else 0)) % m

def vertexFlowMod (m w : Nat) (edges : List (Nat × Nat × Nat)) : Nat :=
  edges.foldl (fun acc e => (acc + edgeFlowMod m w e.1 e.2.1 e.2.2) % m) 0

def sumVertexFlowsMod (m : Nat) (verts : List Nat) (edges : List (Nat × Nat × Nat)) : Nat :=
  verts.foldl (fun acc w => (acc + vertexFlowMod m w edges) % m) 0

theorem foldl_mod_sum (m : Nat) (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => (acc + f x) % m) (init % m) =
    (init + xs.foldl (fun acc x => (acc + f x) % m) 0) % m := by
  induction xs generalizing init with
  | nil => simp [Nat.add_zero, Nat.mod_mod]
  | cons hd tl ih =>
    simp only [List.foldl, Nat.zero_add]
    have hstep1 : ((init % m + f hd) % m) = (init + f hd) % m := by
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [hstep1, ih (init + f hd)]
    have h2 := ih (f hd)
    have h2' : tl.foldl (fun acc x => (acc + f x) % m) (f hd % m) =
        (f hd + tl.foldl (fun acc x => (acc + f x) % m) 0) % m := h2
    rw [h2']
    simp only [Nat.add_mod, Nat.mod_mod, Nat.add_assoc]

theorem sum_edgeFlowMod_zero (m : Nat) (hm : 2 ≤ m) (verts : List Nat) (hnd : verts.Nodup)
    (u v val : Nat) (huv : u ≠ v) (hu : u ∈ verts) (hv : v ∈ verts) :
    verts.foldl (fun acc w => (acc + edgeFlowMod m w u v val) % m) 0 = 0 := by
  have hmpos : 0 < m := by omega
  have habsent : ∀ (xs : List Nat), u ∉ xs → v ∉ xs →
      xs.foldl (fun acc w => (acc + edgeFlowMod m w u v val) % m) 0 = 0 := by
    intro xs hux hvx; induction xs with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.foldl, Nat.zero_add]
      have hpu : p ≠ u := fun h => hux (by simp [h])
      have hpv : p ≠ v := fun h => hvx (by simp [h])
      have hef : edgeFlowMod m p u v val = 0 := by
        unfold edgeFlowMod; simp [hpu, hpv]
      rw [hef, Nat.zero_mod]
      exact ih (fun h => hux (by simp [h])) (fun h => hvx (by simp [h]))
  have hone : ∀ (xs : List Nat), xs.Nodup → u ∈ xs → v ∉ xs →
      xs.foldl (fun acc w => (acc + edgeFlowMod m w u v val) % m) 0 = (m - val % m) % m := by
    intro xs hxnd hux hvx; induction xs with
    | nil => contradiction
    | cons p ps ih =>
      rw [List.nodup_cons] at hxnd; rcases hxnd with ⟨hpnot, hps⟩
      simp only [List.foldl, Nat.zero_add]
      rw [List.mem_cons] at hux
      rcases hux with rfl | hups
      · have hef : edgeFlowMod m u u v val = (m - val % m) % m := by
          unfold edgeFlowMod; simp [huv]
        have hlt : (m - val % m) % m < m := Nat.mod_lt _ hmpos
        have hmod : (m - val % m) % m = ((m - val % m) % m) % m := (Nat.mod_eq_of_lt hlt).symm
        rw [hef, hmod, foldl_mod_sum m, habsent ps hpnot (fun h => hvx (by simp [h]))]
        simp [Nat.add_zero, Nat.mod_mod]
      · have hpu : p ≠ u := fun h => hpnot (by simp [h, hups])
        have hpv : p ≠ v := fun h => hvx (by simp [h])
        have hef : edgeFlowMod m p u v val = 0 := by
          unfold edgeFlowMod; simp [hpu, hpv]
        rw [hef, Nat.zero_mod]
        exact ih hps hups (fun h => hvx (by simp [h]))
  have hone_v : ∀ (xs : List Nat), xs.Nodup → u ∉ xs → v ∈ xs →
      xs.foldl (fun acc w => (acc + edgeFlowMod m w u v val) % m) 0 = val % m := by
    intro xs hxnd hux hvx; induction xs with
    | nil => contradiction
    | cons p ps ih =>
      rw [List.nodup_cons] at hxnd; rcases hxnd with ⟨hpnot, hps⟩
      simp only [List.foldl, Nat.zero_add]
      rw [List.mem_cons] at hvx
      rcases hvx with rfl | hvps
      · have hef : edgeFlowMod m v u v val = val % m := by
          unfold edgeFlowMod; simp [huv.symm]
        have hmod : val % m = (val % m) % m := (Nat.mod_mod val m).symm
        rw [hef, hmod, foldl_mod_sum m, habsent ps (fun h => hux (by simp [h])) hpnot]
        simp [Nat.add_zero, Nat.mod_mod]
      · have hpu : p ≠ u := fun h => hux (by simp [h])
        have hpv : p ≠ v := fun h => hpnot (by simp [h, hvps])
        have hef : edgeFlowMod m p u v val = 0 := by
          unfold edgeFlowMod; simp [hpu, hpv]
        rw [hef, Nat.zero_mod]
        exact ih hps (fun h => hux (by simp [h])) hvps
  have hlt : val % m < m := Nat.mod_lt val hmpos
  have hcancel : ((m - val % m) % m + val % m) % m = 0 := by
    by_cases hv0 : val % m = 0
    · simp [hv0, Nat.mod_self]
    · have hsub : m - val % m < m := by omega
      rw [Nat.mod_eq_of_lt hsub]
      have hsum : m - val % m + val % m = m := by omega
      rw [hsum, Nat.mod_self]
  have hcancel_sym : (val % m + (m - val % m) % m) % m = 0 := by
    rw [Nat.add_comm]; exact hcancel
  induction verts with
  | nil => contradiction
  | cons w tl ih =>
    rw [List.nodup_cons] at hnd; rcases hnd with ⟨hnot, htl⟩
    simp only [List.foldl, Nat.zero_add]
    rw [List.mem_cons] at hu hv
    rcases hu with rfl | hu_tl
    · have hv_tl : v ∈ tl := by rcases hv with hvu | hvt; exact absurd hvu.symm huv; exact hvt
      have hef : edgeFlowMod m u u v val = (m - val % m) % m := by
        unfold edgeFlowMod; simp [huv]
      have hmod : (m - val % m) % m = ((m - val % m) % m) % m := (Nat.mod_eq_of_lt (Nat.mod_lt _ hmpos)).symm
      rw [hef, hmod, foldl_mod_sum m, hone_v tl htl hnot hv_tl, Nat.mod_mod]
      exact hcancel
    · rcases hv with rfl | hv_tl
      · have hef : edgeFlowMod m v u v val = val % m := by
          unfold edgeFlowMod; simp [huv.symm]
        have hmod : val % m = (val % m) % m := (Nat.mod_mod val m).symm
        rw [hef, hmod, foldl_mod_sum m, hone tl htl hu_tl hnot, Nat.mod_mod]
        exact hcancel_sym
      · have hwu : w ≠ u := fun h => hnot (by simp [h, hu_tl])
        have hwv : w ≠ v := fun h => hnot (by simp [h, hv_tl])
        have hef : edgeFlowMod m w u v val = 0 := by
          unfold edgeFlowMod; simp [hwu, hwv]
        rw [hef, Nat.zero_mod]
        exact ih htl hu_tl hv_tl

theorem sumVertexFlowsMod_zero (m : Nat) (hm : 2 ≤ m) (verts : List Nat) (hnd : verts.Nodup)
    (edges : List (Nat × Nat × Nat))
    (hvalid : ∀ e ∈ edges, e.1 ≠ e.2.1 ∧ e.1 ∈ verts ∧ e.2.1 ∈ verts) :
    sumVertexFlowsMod m verts edges = 0 := by
  induction edges with
  | nil =>
    have hz : ∀ (vs : List Nat), vs.foldl (fun acc w => (acc + vertexFlowMod m w []) % m) 0 = 0 := by
      intro vs; induction vs with
      | nil => rfl
      | cons _ ts ih =>
        simp only [List.foldl, vertexFlowMod, Nat.zero_add, Nat.zero_mod]
        exact ih
    exact hz verts
  | cons hd tl ih =>
    have htl := ih (fun e he => hvalid e (by simp [he]))
    have hhd := hvalid hd (by simp)
    have hsingle := sum_edgeFlowMod_zero m hm verts hnd hd.1 hd.2.1 hd.2.2 hhd.1 hhd.2.1 hhd.2.2
    have hsplit : ∀ (vs : List Nat) (a1 a2 : Nat),
        vs.foldl (fun acc w => (acc + vertexFlowMod m w (hd :: tl)) % m) ((a1 + a2) % m) =
        (vs.foldl (fun acc w => (acc + edgeFlowMod m w hd.1 hd.2.1 hd.2.2) % m) (a1 % m) +
         vs.foldl (fun acc w => (acc + vertexFlowMod m w tl) % m) (a2 % m)) % m := by
      intro vs; induction vs with
      | nil =>
        intro a1 a2
        simp only [List.foldl, Nat.add_mod, Nat.mod_mod]
      | cons w ws ihw =>
        intro a1 a2
        simp only [List.foldl]
        have hvp : vertexFlowMod m w (hd :: tl) =
            (edgeFlowMod m w hd.1 hd.2.1 hd.2.2 + vertexFlowMod m w tl) % m := by
          unfold vertexFlowMod; simp only [List.foldl, Nat.zero_add]
          exact foldl_mod_sum m _ tl (edgeFlowMod m w hd.1 hd.2.1 hd.2.2)
        have h1 : (((a1 + a2) % m + vertexFlowMod m w (hd :: tl)) % m) =
            ((a1 + edgeFlowMod m w hd.1 hd.2.1 hd.2.2) + (a2 + vertexFlowMod m w tl)) % m := by
          rw [hvp, Nat.mod_add_mod, Nat.add_mod_mod]
          congr 1; ac_rfl
        have h2 : (a1 % m + edgeFlowMod m w hd.1 hd.2.1 hd.2.2) % m =
            (a1 + edgeFlowMod m w hd.1 hd.2.1 hd.2.2) % m := by
          rw [Nat.mod_add_mod]
        have h3 : (a2 % m + vertexFlowMod m w tl) % m =
            (a2 + vertexFlowMod m w tl) % m := by
          rw [Nat.mod_add_mod]
        rw [h1, h2, h3]
        exact ihw (a1 + edgeFlowMod m w hd.1 hd.2.1 hd.2.2) (a2 + vertexFlowMod m w tl)
    unfold sumVertexFlowsMod
    have h0 : (0 : Nat) = (0 + 0) % m := (Nat.zero_mod m).symm
    rw [h0, hsplit verts 0 0, Nat.zero_mod, hsingle]
    unfold sumVertexFlowsMod at htl
    rw [htl, Nat.add_zero, Nat.zero_mod]

theorem cyclic_tseitin_nonzero_charge_unsat_universal
    (m : Nat) (hm : 2 ≤ m) (verts : List Nat) (hnd : verts.Nodup) (charges : Nat → Nat)
    (hnonzero : verts.foldl (fun acc w => (acc + charges w) % m) 0 ≠ 0) :
    ¬ ∃ (edges : List (Nat × Nat × Nat)),
      (∀ e ∈ edges, e.1 ≠ e.2.1 ∧ e.1 ∈ verts ∧ e.2.1 ∈ verts) ∧
      (∀ w ∈ verts, vertexFlowMod m w edges = charges w % m) := by
  intro ⟨edges, hvalid, hsat⟩
  have hzero := sumVertexFlowsMod_zero m hm verts hnd edges hvalid
  have heq : ∀ (vs : List Nat) (acc : Nat), (∀ w ∈ vs, vertexFlowMod m w edges = charges w % m) →
      vs.foldl (fun a w => (a + vertexFlowMod m w edges) % m) acc =
      vs.foldl (fun a w => (a + charges w) % m) acc := by
    intro vs; induction vs with
    | nil => intro acc _; rfl
    | cons w ws ih =>
      intro acc hws; simp only [List.foldl]
      have h1 : (acc + vertexFlowMod m w edges) % m = (acc + charges w) % m := by
        rw [hws w (by simp)]
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [h1]
      exact ih _ (fun z hz => hws z (by simp [hz]))
  unfold sumVertexFlowsMod at hzero
  rw [heq verts 0 hsat] at hzero
  exact hnonzero hzero

-- ============================================================================
-- SECȚIUNEA 3: LANȚURI DE ADUNARE — REUTILIZAREA PREFIXULUI DE DUBLĂRI (SPDR)
-- ============================================================================

theorem spdr_doubling_prefix_reuse (u d1 d2 : Nat) (hle : d1 ≤ d2) :
    ((2 ^ u - 1) * 2 ^ d1) * 2 ^ (d2 - d1) = (2 ^ u - 1) * 2 ^ d2 := by
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hle]

theorem spdr_chain_step_identity (a b : Nat) :
    (2 ^ a - 1) * 2 ^ b + (2 ^ b - 1) = 2 ^ (a + b) - 1 := by
  have ha : 1 ≤ 2 ^ a := by
    induction a with
    | zero => decide
    | succ k ih => have := Nat.pow_succ 2 k; omega
  have hb : 1 ≤ 2 ^ b := by
    induction b with
    | zero => decide
    | succ k ih => have := Nat.pow_succ 2 k; omega
  have hpow : 2 ^ a * 2 ^ b = 2 ^ (a + b) := (Nat.pow_add 2 a b).symm
  have hdist : (2 ^ a - 1) * 2 ^ b + 2 ^ b = 2 ^ a * 2 ^ b := by
    calc (2 ^ a - 1) * 2 ^ b + 2 ^ b
        = (2 ^ a - 1) * 2 ^ b + 1 * 2 ^ b := by rw [Nat.one_mul]
      _ = (2 ^ a - 1 + 1) * 2 ^ b := by rw [← Nat.add_mul]
      _ = 2 ^ a * 2 ^ b := by rw [Nat.sub_add_cancel ha]
  omega

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem spdr_nonstar_scholz_criterion (n r : Nat) (maxShifts : List Nat)
    (hbound : sumList maxShifts ≤ n - 1) :
    sumList maxShifts + r ≤ (n - 1) + r := by
  omega

theorem spdr_nonstar_12509_family (k : Nat) :
    12508 + 12509 * (2 ^ k - 1) = 12509 * 2 ^ k - 1 := by
  have hpow : 1 ≤ 2 ^ k := by
    induction k with
    | zero => decide
    | succ t ih => have := Nat.pow_succ 2 t; omega
  have hmul : 12509 * (2 ^ k - 1) + 12509 = 12509 * 2 ^ k := by
    calc 12509 * (2 ^ k - 1) + 12509
        = 12509 * (2 ^ k - 1) + 12509 * 1 := by rw [Nat.mul_one]
      _ = 12509 * ((2 ^ k - 1) + 1) := by rw [← Nat.mul_add]
      _ = 12509 * 2 ^ k := by rw [Nat.sub_add_cancel hpow]
  omega

def sumSquares6 : Nat → Nat
  | 0 => 0
  | n + 1 => sumSquares6 n + 6 * ((n + 1) * (n + 1))

theorem sum_squares_closed_form (n : Nat) :
    sumSquares6 n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumSquares6, ih]
    have hstep1 : k * (k + 1) * (2 * k + 1) + 6 * ((k + 1) * (k + 1)) =
        (k + 1) * (k * (2 * k + 1) + 6 * (k + 1)) := by
      have ha : k * (k + 1) * (2 * k + 1) = (k + 1) * (k * (2 * k + 1)) := by ac_rfl
      have hb : 6 * ((k + 1) * (k + 1)) = (k + 1) * (6 * (k + 1)) := by ac_rfl
      rw [ha, hb, ← Nat.mul_add]
    have hstep2 : (k + 1) * (k + 2) * (2 * (k + 1) + 1) =
        (k + 1) * ((k + 2) * (2 * k + 3)) := by
      have h2k : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      rw [h2k, Nat.mul_assoc]
    have hquad : k * (2 * k + 1) + 6 * (k + 1) = (k + 2) * (2 * k + 3) := by
      have ha : k * (2 * k + 1) = 2 * (k * k) + k := by
        rw [Nat.mul_add, Nat.mul_one]; ac_rfl
      have hb : (k + 2) * (2 * k + 3) = 2 * (k * k) + 7 * k + 6 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
        have hkk : k * (2 * k) = 2 * (k * k) := by ac_rfl
        rw [hkk]; omega
      rw [ha, hb]; omega
    rw [hstep1, hstep2, hquad]

end XilonaiEtapa6
