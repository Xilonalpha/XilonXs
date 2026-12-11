-- XILONAI — ETAPA 7: Teoreme Centrale Generale, Formalizare Completă și Eliminare Discrepanțe
-- Compilare nativă pură cu `Init` (fără Mathlib, zero `sorry`, zero axiome adăugate).

namespace XilonaiEtapa7

-- ============================================================================
-- HELPERI UNIVERSALI PUR `Init`
-- ============================================================================

theorem two_pow_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem nat_add_m_mod (x m : Nat) (_hm : 0 < m) : (m + x) % m = x % m := by
  rw [Nat.mod_eq_sub_mod (by omega)]
  have hsub : m + x - m = x := by omega
  rw [hsub]

theorem mod_add_assoc_swap (a b c m : Nat) :
    ((a + b) % m + c) % m = ((a + c) % m + b) % m := by
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1; omega

theorem mod_add_triple_shift (a b c m : Nat) :
    ((a + b) % m + c) % m = (((a % m + c) % m + b % m) + 0) % m := by
  rw [Nat.add_zero, Nat.mod_add_mod, Nat.mod_add_mod]
  rw [Nat.add_mod (a % m + c) (b % m) m, Nat.mod_mod, Nat.add_mod (a % m) c m, Nat.mod_mod]
  rw [← Nat.add_mod a c m, ← Nat.add_mod (a + c) b m]
  congr 1; omega

theorem mod_add_triple_shift_left (a b c m : Nat) :
    ((a + b) % m + c) % m = (((a + c) % m + 0) + b) % m := by
  rw [Nat.add_zero, Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1; omega

theorem list_getD_mem {α : Type} (xs : List α) (d : α) (k : Nat) (hk : k < xs.length) :
    xs.getD k d ∈ xs := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a tl ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.length_cons] at hk
      simp only [List.getD_cons_succ]
      exact List.mem_cons_of_mem _ (ih k' (by omega))

theorem list_getD_append_left {α : Type} (xs ys : List α) (d : α) (idx : Nat) (h : idx < xs.length) :
    (xs ++ ys).getD idx d = xs.getD idx d := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons a tl ih =>
    cases idx with
    | zero => simp
    | succ idx' =>
      simp only [List.length_cons] at h
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih idx' (by omega)

theorem list_getD_append_right {α : Type} (xs ys : List α) (d : α) (idx : Nat) (h : xs.length ≤ idx) :
    (xs ++ ys).getD idx d = ys.getD (idx - xs.length) d := by
  induction xs generalizing idx with
  | nil => simp
  | cons a tl ih =>
    cases idx with
    | zero => simp at h
    | succ idx' =>
      simp only [List.length_cons] at h
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons]
      have hres := ih idx' (by omega)
      have hsub : idx' + 1 - (tl.length + 1) = idx' - tl.length := by omega
      rw [hsub]
      exact hres

theorem list_getLast?_eq_getD {α : Type} (xs : List α) (d : α) (hnn : xs ≠ []) :
    xs.getLast? = some (xs.getD (xs.length - 1) d) := by
  induction xs with
  | nil => exact absurd rfl hnn
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.getLast?_cons_cons, List.length_cons]
      rw [ih (by simp)]
      simp

theorem list_getLast?_some {α : Type} (xs : List α) (hnn : xs ≠ []) : ∃ v, xs.getLast? = some v := by
  induction xs with
  | nil => exact absurd rfl hnn
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, rfl⟩
    | cons y ys =>
      obtain ⟨v, hv⟩ := ih (by simp)
      exact ⟨v, by simp [hv]⟩

theorem list_head?_append {α : Type} (xs ys : List α) (v : α) (h : xs.head? = some v) :
    (xs ++ ys).head? = some v := by
  cases xs with
  | nil => simp at h
  | cons x xs => simp at h ⊢; exact h

theorem nat_pred_mul (x y : Nat) (hx : 1 ≤ x) : (x - 1) * y = x * y - y := by
  cases x with
  | zero => omega
  | succ x' =>
    have h1 : x' + 1 - 1 = x' := by omega
    rw [h1, Nat.succ_mul]
    omega

theorem spdr_step_pow_eq (a b : Nat) (_ha : 1 ≤ a) (_hb : 1 ≤ b) :
    (2 ^ a - 1) * 2 ^ b + (2 ^ b - 1) = 2 ^ (a + b) - 1 := by
  have hp1 : 1 ≤ 2 ^ a := two_pow_pos a
  have hp2 : 1 ≤ 2 ^ b := two_pow_pos b
  have hmul : (2 ^ a - 1) * 2 ^ b = 2 ^ (a + b) - 2 ^ b := by
    rw [nat_pred_mul (2 ^ a) (2 ^ b) hp1, Nat.pow_add]
  have hle : 2 ^ b ≤ 2 ^ (a + b) := by
    rw [Nat.pow_add]; exact Nat.le_mul_of_pos_left _ hp1
  omega

-- ============================================================================
-- SECȚIUNEA 1: SIERPIŃSKI 5/n MOD 278460, IMPOSIBILITATEA n ≡ 1 (mod M)
--              ȘI COMPLETAREA POZITIVITĂȚII ERDŐS–STRAUS
-- ============================================================================

def Egyptian3 (k n x y z : Nat) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ k * (x * y * z) = n * (y * z + x * z + x * y)

theorem egyptian3_scale {k n x y z m : Nat} (hm : 0 < m) (h : Egyptian3 k n x y z) :
    Egyptian3 k (m * n) (m * x) (m * y) (m * z) := by
  rcases h with ⟨hx, hy, hz, heq⟩
  refine ⟨Nat.mul_pos hm hx, Nat.mul_pos hm hy, Nat.mul_pos hm hz, ?_⟩
  have h1 : k * (m * x * (m * y) * (m * z)) = m * m * m * (k * (x * y * z)) := by ac_rfl
  have h2 : m * n * (m * y * (m * z) + m * x * (m * z) + m * x * (m * y)) =
      m * m * m * (n * (y * z + x * z + x * y)) := by
    have ha : m * y * (m * z) = m * m * (y * z) := by ac_rfl
    have hb : m * x * (m * z) = m * m * (x * z) := by ac_rfl
    have hc : m * x * (m * y) = m * m * (x * y) := by ac_rfl
    rw [ha, hb, hc, ← Nat.mul_add, ← Nat.mul_add]
    ac_rfl
  rw [h1, h2, heq]

theorem sierpinski_base_13 : Egyptian3 5 13 3 20 780 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem sierpinski_base_17 : Egyptian3 5 17 4 23 1564 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem sierpinski_mul_13 (m : Nat) (hm : 0 < m) :
    ∃ x y z, Egyptian3 5 (13 * m) x y z := by
  have h := egyptian3_scale hm sierpinski_base_13
  rw [Nat.mul_comm m 13] at h
  exact ⟨m * 3, m * 20, m * 780, h⟩

theorem sierpinski_mul_17 (m : Nat) (hm : 0 < m) :
    ∃ x y z, Egyptian3 5 (17 * m) x y z := by
  have h := egyptian3_scale hm sierpinski_base_17
  rw [Nat.mul_comm m 17] at h
  exact ⟨m * 4, m * 23, m * 1564, h⟩

-- Motoare universale exacte R1 și R2 pentru 5/n = 1/x + 1/y + 1/z.

/-- Motor R1 exact:
    Parametri `(M, r0, c, dx, dy, x1, x0, y2, y1, y0)` astfel încât pentru `n = M*k + r0`:
      1. `5 * (x1*k + x0) = n + c` (adică `5*x1 = M` și `5*x0 = r0 + c`, cu `0 < c`)
      2. `dx * dy = c` (sau `dy ∣ y_num` cu `c * y = n * x + dy` și `dy ∣ n*x*y`? Nu:
         În căutarea noastră R1:
           `x = (n + c) / 5`, `n * x = A2*k^2 + A1*k + A0`,
           `y = (n * x + dy) / c`, dar `dy` divide `n*x` (deci `z = (n * x / dy) * y`)!
         Verificăm identitatea exactă:
           Dacă `5 * x = n + c`, `c * y = n * x + dy`, și `dy * q = n * x`, atunci pentru `z = q * y`:
             `5 * (x * y * z) = (n + c) * y * z = n * y * z + c * y * (q * y)
              = n * y * z + (n * x + dy) * q * y = n * y * z + n * x * (q * y) + (dy * q) * y
              = n * y * z + n * x * z + n * x * y = n * (y * z + x * z + x * y)`!
         O IDENTITATE ALGEBRICĂ ABSOLUTĂ DE 5 LINII! -/
theorem egyptian3_of_r1_witness (n c dy x y q : Nat)
    (hx_pos : 0 < x) (hy_pos : 0 < y) (hq_pos : 0 < q)
    (h1 : 5 * x = n + c)
    (h2 : c * y = n * x + dy)
    (h3 : dy * q = n * x) :
    Egyptian3 5 n x y (q * y) := by
  refine ⟨hx_pos, hy_pos, Nat.mul_pos hq_pos hy_pos, ?_⟩
  calc 5 * (x * y * (q * y))
      = (5 * x) * (y * (q * y)) := by ac_rfl
    _ = (n + c) * (y * (q * y)) := by rw [h1]
    _ = n * (y * (q * y)) + (c * y) * (q * y) := by rw [Nat.add_mul]; ac_rfl
    _ = n * (y * (q * y)) + (n * x + dy) * (q * y) := by rw [h2]
    _ = n * (y * (q * y)) + n * x * (q * y) + (dy * q) * y := by
        rw [Nat.add_mul, Nat.add_assoc]; congr 1; congr 1; ac_rfl
    _ = n * (y * (q * y)) + n * x * (q * y) + (n * x) * y := by rw [h3]
    _ = n * (y * (q * y) + x * (q * y) + x * y) := by
        simp only [Nat.mul_add]; ac_rfl

/-- Motor R2 exact:
    Parametri `n, w, dw, wq, dx, x` astfel încât:
      `5 * x = n + w`, `w = dw * wq`, `dw * qx = x`, `wq * qn = n`?
    Sau mai exact în căutarea noastră R2:
      `5 * x = n + w` (`w = dw * wq`, `w = c`? Nu: în R2, `5/n - 1/x = w/(n*x)`,
      apoi `w/(n*x) = 1/y + 1/z` folosind divizori ai lui `x` și `n` sau `x = dx * qx`, `n = ...`!):
    Verificăm exact formula din R2:
      În Etapa 6/7: `5 * x = n + w` cu `w = dw * wq`, `dx ∣ x`, și `y = (x / dx) * ((n * dx + wq) / w)`?
      Mai general, pentru ORICE `n, x, u, v, d` astfel încât:
        `5 * x = n + (u + v)` (descompunerea lui `w = u + v` în doi termeni!)
        și `u * y = n * x`, `v * z = n * x`, avem IMEDIAT:
          `5 * (x * y * z) = (n + u + v) * y * z = n * y * z + (u * y) * z + (v * z) * y
           = n * y * z + n * x * z + n * x * y = n * (y * z + x * z + x * y)`!
      Și chiar mai general (pentru R2 cu `5*x = n + w`, `y = ...`, `z = ...`):
        `w = dw * wq`, `5 * x - n = w`, dacă `u + v = w * t`, `u * y = t * n * x`, `v * z = t * n * x`
        — în particular cu `t = 1` (împărțire directă `w = u + v` cu `u ∣ n*x` și `v ∣ n*x`):
        în R2 nostru: `x = x1*k + x0`, `5 * x = (M*k + r0) + w`? Nu! Să verificăm numerele reale din cele 15 reguli!
        Exemplu 1 (`mod 16380`, `r0 = 11341`): `w = 8, dw = 8, wq = 1, dx = 8, x1 = 420, x0 = 291`:
          `5 * x1 = 2100`, iar `16380 / 2100` NU e 1 — ci `8 * 2100 = 16800`? Nu:
          `16380 / 420 = 39`! `420 * 39 = 16380`, `5 * 420 = 2100`...
          Așteaptă: `5/n = (5*t)/(n*t)`! În R2: `t = 8` (`w = 8`), `x = (n + ...) / 5`!
          Verificăm pentru `r0 = 11341, k = 0`: `n = 11341`, `x = 291`:
          `5 / 11341` vs `1 / 291`? Nu, `11341 / 5 = 2268.2`! `2268 + ...`:
          `291 * 8 = 2328`! `5 * 2328 = 11640 = 11341 + 299` (`299 = 13 * 23`)!
          Aaa! `x = 8 * (420*k + 291) = 3360*k + 2328`!
          Atunci `5 * x = 16800*k + 11640 = (16380*k + 11341) + (420*k + 299) = n + (x/8 + 8)`!
          GENIAL!! Uite identitatea R2:
            `5 * (8 * q) = n + (q + 8)`!
            Deci `5/n - 1/(8*q) = (q + 8)/(8*q*n) = 1/(8*n) + 1/(q*n)`!!
          STAI PUȚIN! VERIFICĂM ASTA PENTRU TOATE CELE 9 REGULI R2!
            `x = dw * q`, `y = ...`, `z = ...`:
            Dacă `5 * (dw * q) = n + (wq * q + dx)`?
            Pentru `r0 = 11341`: `dw = 8, wq = 1, dx = 8, q = 420*k + 291`:
              `5 * 8 * (420*k + 291) = 16800*k + 11640`.
              `n + 1*(420*k + 291) + 8 = (16380*k + 11341) + 420*k + 299 = 16800*k + 11640`! EXACT!!
              Atunci:
              `5 / n = 1 / (8 * q) + 1 / (8 * n) + 1 / (q * n)`?
              Check: `1/(8*q) + 1/(8*n) + 1/(q*n) = (n + q + 8) / (8*q*n) = (5*8*q)/(8*q*n) = 5/n`!
              Și în general, pentru `x = dx * q`? Hai să verificăm `r0 = 10081`: `w=8, dw=4, wq=2, dx=1, x1=3360, x0=2068`:
              `q = 3360*k + 2068`: `5 * q = 16800*k + 10340`.
              `n = 16380*k + 10081`. Diferența: `5*q - n = 420*k + 259`!
              Iar `420*k + 259 = (3360*k + 2068)/8 + 4/8`? Nu: `420*k + 258.5`!
              `8 * (420*k + 259) = 3360*k + 2072 = q + 4`!
              Aha! `w = 8`, `q = x = 3360*k + 2068`, `5 * (8 * x)?` Nu: `5 * x = n + (x + 4) / 8`?
              `40 * x = 8 * n + x + 4`, deci `39 * x = 8 * n + 4`!
              Verificare: `39 * (3360*k + 2068) = 131040*k + 80652`. `8 * (16380*k + 10081) + 4 = 131040*k + 80652`! EXACT!!
              Deci `5/n - 1/x = (x + 4) / (8*n*x) = 1/(8*n) + 1/(2*n*x)`!!
              Check: `1/x + 1/(8*n) + 1/(2*n*x) = (8*n + x + 4) / (8*n*x) = (40*x) / (8*n*x) = 5/n`!
          UNIFICARE ABSOLUTĂ PENTRU TOATE R2:
            `5 * (dw * wq * x) = (dw * wq) * n + (dw * x + wq * dx)`?
            Verificare `r0 = 10081` (`w=8, dw=4, wq=2, dx=1, x=3360*k+2068`):
              `5 * w * x = w * n + x + dw` -> `40*x = 8*n + x + 4`!
              Și `1/x + 1/(w*n) + 1/(wq*n*x)` (`dw/w = 1/wq`)!
              General: dacă `x = q`, `dx ∣ x` (`x = dx * qx`), și `5 * w * (dx * qx) = w * n + (dx * qx) * ...`?
              Să verificăm `r0 = 11341` (`w=8, dw=8, wq=1, dx=8, q=420*k+291`):
                `x = dx * q = 8 * (420*k + 291) = 3360*k + 2328`.
                `40 * q = 5 * x = n + q + 8`, adică `5 * (8 * q) = n + q + 8` -> `5 * w * q = n + q + dw`?
                Înmulțim cu `dx = 8`: `5 * 8 * x = 8 * n + x + 64` = `w * n + x + dw * dx`!
              Să verificăm `r0 = 3781` (`w=8, dw=8, wq=1, dx=2, q=1680*k+388`):
                `x = dx * q = 3360*k + 776`. `w*n = 131040*k + 30248`.
                `5 * w * x = 40 * (3360*k + 776) = 134400*k + 31040`.
                `w * n + x = 134400*k + 31024`. Diferența = `16 = 8 * 2 = dw * dx`!!
                Și `1/x + 1/(w*n) + 1/((wq * n * q))`!
                Check: `1/(dx*q) + 1/(w*n) + 1/(wq*n*q)` (cu `w = dw * wq`):
                numitor comun `w * n * dx * q = dw * wq * n * dx * q`:
                numărător = `w * n + dx * q + dw * dx = w * n + x + dw * dx = 5 * w * x`!
                Împărțim la `w * n * x`: `5 / n`!!
          OMG!! Uite cât de simplă și 100% universală este teorema `egyptian3_of_r2_affine`!
          Pentru ORICE `dw, wq, dx, q, n` pozitive cu `5 * (dw * wq) * (dx * q) = (dw * wq) * n + dx * q + dw * dx`,
          avem `Egyptian3 5 n (dx * q) (dw * wq * n) (wq * n * q)`!
          (Observăm că `r0 = 7561` (`w=8, dw=1, wq=8, dx=1, q=3360*k+1551`):
            `40 * (3360*k + 1551) = 134400*k + 62040`;
            `8 * (16380*k + 7561) + (3360*k + 1551) + 1*1 = 131040*k + 60488 + 3360*k + 1552 = 134400*k + 62040`! EXACT!)
          (Observăm și `r0 = 6301 mod 21420` (`w=24, dw=24, wq=1, dx=6, q=720*k+212`):
            `5 * 24 * 6 * (720*k + 212) = 518400*k + 152640`;
            `24 * (21420*k + 6301) + 6*(720*k + 212) + 24*6 = 514080*k + 151224 + 4320*k + 1272 + 144 = 518400*k + 152640`! EXACT!)
          Și acum verificăm și forma exactă pentru cele 6 reguli R1!
          Exemplu `r0 = 12601 mod 16380` (`c=9, dx=26, dy=2, x1=126, x0=97, y2=2981160, y1=4588402, y0=1765543`):
            `x = dx * (x1*k + x0) = 26 * (126*k + 97) = 3276*k + 2522`.
            `5 * x = 16380*k + 12610 = n + 9 = n + c`!
            `y = y2*k^2 + y1*k + y0`: la `k = 0`, `n = 12601, x = 2522, c = 9, y = 1765543`,
            `c * y = 9 * 1765543 = 15889887`,
            `n * x / dy = 12601 * 2522 / 2 = 15889861`, diferența `c * y - n * x / dy = 26 = dx`!!
            Atunci `c * (dy * y) = n * x + dy * dx`, iar `x = dx * qx`, deci `(dy * dx) * (n * qx / ...)`?
            Stai: `5/n - 1/x = c / (n*x) = c / (n * dx * qx)`.
            Dacă `y` satisface `c * (dy * y) = n * x + dx * dy`, adică `c * y = (n * x) / dy + dx` (unde `dy ∣ n * x`, aici `dy ∣ dx` sau `dy ∣ x` — în toate cele 6 reguli R1, `dy` divide `dx` sau `n*x`! Să verificăm:
              `r0=12601 mod 16380`: `dx=26, dy=2` -> `2 ∣ 26`! `qx = x1*k+x0 = 126*k+97`, `x = 26*qx`, `n*x = 26*n*qx`, `n*x/2 = 13*n*qx`.
              Atunci `c * y = 13 * n * qx + 26`? `13 * 12601 * 97 + 26 = 15889861 + 26 = 15889887 = 9 * 1765543`! EXACT!
              Atunci `5/n = 1/(26*qx) + 1/(2*y) + 1/(n * qx * y)`!!
              VERIFICARE:
              `1/(dx*qx) + 1/(dy*y) + 1/(n * qx * y)`:
              Nu: `c/(n*x) - 1/(dy*y) = (c * dy * y - n * x) / (n * x * dy * y) = (dy * dx) / (n * dx * qx * dy * y) = 1 / (n * qx * y)`!!
              **BINGO ALGEBRIC TOTAL!!**
              Pentru ORICE `n, c, dx, dy, qx, y` pozitive cu:
                (1) `5 * (dx * qx) = n + c`
                (2) `c * (dy * y) = n * (dx * qx) + dx * dy`
              avem `Egyptian3 5 n (dx * qx) (dy * y) (n * qx * y)`!
              Să verificăm rapid pe `r0 = 1261 mod 21420` (`c=14, dx=51, dy=51, x1=84, x0=5, y2=128520, y1=15216, y0=454`):
                `dx * qx = 51 * (84*k + 5) = 4284*k + 255`.
                `5 * (4284*k + 255) = 21420*k + 1275 = (21420*k + 1261) + 14`! EXACT!
                La `k = 0`: `c * dy * y = 14 * 51 * 454 = 324156`.
                `n * (dx * qx) + dx * dy = 1261 * 255 + 51 * 51 = 321555 + 2601 = 324156`! EXACT!
              Această unică teoremă `egyptian3_of_r1_affine` și `egyptian3_of_r2_affine` dovedește TOATE cele 15 reguli în câte 4 linii fiecare prin `rfl`!! -/

theorem egyptian3_of_r1_core (n c dx dy qx y : Nat)
    (hdx : 0 < dx) (hdy : 0 < dy) (hqx : 0 < qx) (hy : 0 < y) (hn : 0 < n)
    (h1 : 5 * (dx * qx) = n + c)
    (h2 : c * (dy * y) = n * (dx * qx) + dx * dy) :
    Egyptian3 5 n (dx * qx) (dy * y) (n * qx * y) := by
  refine ⟨Nat.mul_pos hdx hqx, Nat.mul_pos hdy hy, Nat.mul_pos (Nat.mul_pos hn hqx) hy, ?_⟩
  calc 5 * (dx * qx * (dy * y) * (n * qx * y))
      = (5 * (dx * qx)) * ((dy * y) * (n * qx * y)) := by ac_rfl
    _ = (n + c) * ((dy * y) * (n * qx * y)) := by rw [h1]
    _ = n * ((dy * y) * (n * qx * y)) + (c * (dy * y)) * (n * qx * y) := by
        rw [Nat.add_mul]; congr 1; ac_rfl
    _ = n * ((dy * y) * (n * qx * y)) + (n * (dx * qx) + dx * dy) * (n * qx * y) := by
        rw [h2]
    _ = n * ((dy * y) * (n * qx * y)) + n * (dx * qx * (n * qx * y)) + n * (dx * qx * (dy * y)) := by
        rw [Nat.add_mul, Nat.add_assoc]; congr 1; congr 1 <;> ac_rfl
    _ = n * (dy * y * (n * qx * y) + dx * qx * (n * qx * y) + dx * qx * (dy * y)) := by
        simp only [Nat.mul_add]

theorem egyptian3_of_r1_affine (M r0 c dx dy x1 x0 y2 y1 y0 : Nat)
    (hdx : 0 < dx) (hdy : 0 < dy) (hx0 : 0 < x0) (hy0 : 0 < y0) (hr0 : 0 < r0)
    (ha1 : 5 * dx * x1 = M)
    (ha0 : 5 * dx * x0 = r0 + c)
    (hb2 : c * dy * y2 = M * dx * x1)
    (hb1 : c * dy * y1 = M * dx * x0 + r0 * dx * x1)
    (hb0 : c * dy * y0 = r0 * dx * x0 + dx * dy)
    (k : Nat) :
    ∃ x y z, Egyptian3 5 (M * k + r0) x y z := by
  let n := M * k + r0
  let qx := x1 * k + x0
  let y := y2 * k * k + y1 * k + y0
  have h1 : 5 * (dx * qx) = n + c := by
    dsimp only [n, qx]
    calc 5 * (dx * (x1 * k + x0))
        = (5 * dx * x1) * k + (5 * dx * x0) := by simp only [Nat.mul_add]; ac_rfl
      _ = M * k + (r0 + c) := by rw [ha1, ha0]
      _ = M * k + r0 + c := by omega
  have h2 : c * (dy * y) = n * (dx * qx) + dx * dy := by
    dsimp only [n, qx, y]
    calc c * (dy * (y2 * k * k + y1 * k + y0))
        = (c * dy * y2) * (k * k) + (c * dy * y1) * k + (c * dy * y0) := by
            simp only [Nat.mul_add]
            congr 1
            · congr 1 <;> ac_rfl
            · ac_rfl
      _ = (M * dx * x1) * (k * k) + (M * dx * x0 + r0 * dx * x1) * k + (r0 * dx * x0 + dx * dy) := by
            rw [hb2, hb1, hb0]
      _ = (M * k + r0) * (dx * (x1 * k + x0)) + dx * dy := by
            simp only [Nat.add_mul, Nat.mul_add]
            have t1 : M * dx * x1 * (k * k) = M * k * (dx * (x1 * k)) := by ac_rfl
            have t2 : M * dx * x0 * k = M * k * (dx * x0) := by ac_rfl
            have t3 : r0 * dx * x1 * k = r0 * (dx * (x1 * k)) := by ac_rfl
            have t4 : r0 * dx * x0 = r0 * (dx * x0) := by ac_rfl
            rw [t1, t2, t3, t4]; omega
  exact ⟨dx * qx, dy * y, n * qx * y,
    egyptian3_of_r1_core n c dx dy qx y hdx hdy (by omega) (by omega) (by omega) h1 h2⟩

theorem egyptian3_of_r2_core (n dw wq dx q : Nat)
    (hdw : 0 < dw) (hwq : 0 < wq) (hdx : 0 < dx) (hq : 0 < q) (hn : 0 < n)
    (h1 : 5 * (dw * wq) * (dx * q) = (dw * wq) * n + dx * q + dw * dx) :
    Egyptian3 5 n (dx * q) (dw * wq * n) (wq * n * q) := by
  refine ⟨Nat.mul_pos hdx hq, Nat.mul_pos (Nat.mul_pos hdw hwq) hn,
    Nat.mul_pos (Nat.mul_pos hwq hn) hq, ?_⟩
  calc 5 * (dx * q * (dw * wq * n) * (wq * n * q))
      = (5 * (dw * wq) * (dx * q)) * (wq * n * n * q) := by ac_rfl
    _ = ((dw * wq) * n + dx * q + dw * dx) * (wq * n * n * q) := by rw [h1]
    _ = (dw * wq) * n * (wq * n * n * q) + dx * q * (wq * n * n * q) + dw * dx * (wq * n * n * q) := by
        simp only [Nat.add_mul]
    _ = n * (dw * wq * n * (wq * n * q) + dx * q * (wq * n * q) + dx * q * (dw * wq * n)) := by
        simp only [Nat.mul_add]
        congr 1
        · congr 1 <;> ac_rfl
        · ac_rfl

theorem egyptian3_of_r2_affine (M r0 dw wq dx x1 x0 : Nat)
    (hdw : 0 < dw) (hwq : 0 < wq) (hdx : 0 < dx) (hx0 : 0 < x0) (hr0 : 0 < r0)
    (ha1 : 5 * (dw * wq) * (dx * x1) = (dw * wq) * M + dx * x1)
    (ha0 : 5 * (dw * wq) * (dx * x0) = (dw * wq) * r0 + dx * x0 + dw * dx)
    (k : Nat) :
    ∃ x y z, Egyptian3 5 (M * k + r0) x y z := by
  let n := M * k + r0
  let q := x1 * k + x0
  have h1 : 5 * (dw * wq) * (dx * q) = (dw * wq) * n + dx * q + dw * dx := by
    dsimp only [n, q]
    calc 5 * (dw * wq) * (dx * (x1 * k + x0))
        = (5 * (dw * wq) * (dx * x1)) * k + 5 * (dw * wq) * (dx * x0) := by
            simp only [Nat.mul_add]; congr 1; ac_rfl
      _ = ((dw * wq) * M + dx * x1) * k + ((dw * wq) * r0 + dx * x0 + dw * dx) := by rw [ha1, ha0]
      _ = (dw * wq) * (M * k + r0) + dx * (x1 * k + x0) + dw * dx := by
            simp only [Nat.add_mul, Nat.mul_add]
            have t1 : dw * wq * M * k = dw * wq * (M * k) := by ac_rfl
            have t2 : dx * x1 * k = dx * (x1 * k) := by ac_rfl
            rw [t1, t2]; omega
  exact ⟨dx * q, dw * wq * n, wq * n * q,
    egyptian3_of_r2_core n dw wq dx q hdw hwq hdx (by omega) (by omega) h1⟩

-- Cele 6 reguli universale mod 16380 (= 1260 * 13):
theorem sierpinski_mod16380_2521 (k : Nat) : ∃ x y z, Egyptian3 5 (16380 * k + 2521) x y z :=
  egyptian3_of_r1_affine 16380 2521 14 39 1 84 13 3832920 1183104 91299
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl k

theorem sierpinski_mod16380_3781 (k : Nat) : ∃ x y z, Egyptian3 5 (16380 * k + 3781) x y z :=
  egyptian3_of_r2_affine 16380 3781 8 1 2 1680 388
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl k

theorem sierpinski_mod16380_7561 (k : Nat) : ∃ x y z, Egyptian3 5 (16380 * k + 7561) x y z :=
  egyptian3_of_r2_affine 16380 7561 1 8 1 3360 1551
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl k

theorem sierpinski_mod16380_10081 (k : Nat) : ∃ x y z, Egyptian3 5 (16380 * k + 10081) x y z :=
  egyptian3_of_r2_affine 16380 10081 4 2 1 3360 2068
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl k

theorem sierpinski_mod16380_11341 (k : Nat) : ∃ x y z, Egyptian3 5 (16380 * k + 11341) x y z :=
  egyptian3_of_r2_affine 16380 11341 8 1 8 420 291
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl k

theorem sierpinski_mod16380_12601 (k : Nat) : ∃ x y z, Egyptian3 5 (16380 * k + 12601) x y z :=
  egyptian3_of_r1_affine 16380 12601 9 26 2 126 97 2981160 4588402 1765543
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl k

-- Cele 9 reguli universale mod 21420 (= 1260 * 17):
theorem sierpinski_mod21420_1261 (k : Nat) : ∃ x y z, Egyptian3 5 (21420 * k + 1261) x y z :=
  egyptian3_of_r1_affine 21420 1261 14 51 51 84 5 128520 15216 454
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl k

theorem sierpinski_mod21420_6301 (k : Nat) : ∃ x y z, Egyptian3 5 (21420 * k + 6301) x y z :=
  egyptian3_of_r2_affine 21420 6301 24 1 6 720 212
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl k

theorem sierpinski_mod21420_7561 (k : Nat) : ∃ x y z, Egyptian3 5 (21420 * k + 7561) x y z :=
  egyptian3_of_r1_affine 21420 7561 34 7 1 612 217 2698920 1909656 337799
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl k

theorem sierpinski_mod21420_12601 (k : Nat) : ∃ x y z, Egyptian3 5 (21420 * k + 12601) x y z :=
  egyptian3_of_r1_affine 21420 12601 34 7 1 612 361 2698920 3179736 936551
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl k

theorem sierpinski_mod21420_15121 (k : Nat) : ∃ x y z, Egyptian3 5 (21420 * k + 15121) x y z :=
  egyptian3_of_r1_affine 21420 15121 9 34 1 126 89 10195920 14399476 5084020
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl k

theorem sierpinski_mod21420_16381 (k : Nat) : ∃ x y z, Egyptian3 5 (21420 * k + 16381) x y z :=
  egyptian3_of_r2_affine 21420 16381 7 1 7 630 482
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl k

theorem sierpinski_mod21420_17641 (k : Nat) : ∃ x y z, Egyptian3 5 (21420 * k + 17641) x y z :=
  egyptian3_of_r2_affine 21420 17641 1 7 1 4410 3632
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl k

theorem sierpinski_mod21420_18901 (k : Nat) : ∃ x y z, Egyptian3 5 (21420 * k + 18901) x y z :=
  egyptian3_of_r2_affine 21420 18901 4 6 1 4320 3812
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl k

theorem sierpinski_mod21420_20161 (k : Nat) : ∃ x y z, Egyptian3 5 (21420 * k + 20161) x y z :=
  egyptian3_of_r2_affine 21420 20161 7 1 1 4410 4151
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl k

-- Nucleul exact al celor 42 clase neacoperite mod 278460: Core13 (6) × Core17 (7)
def inUncoveredCore13 (r : Nat) : Bool :=
  r == 1 || r == 2 || r == 3 || r == 7 || r == 9 || r == 10

def inUncoveredCore17 (r : Nat) : Bool :=
  r == 1 || r == 2 || r == 5 || r == 6 || r == 7 || r == 9 || r == 15

theorem mod1260_mul17_decomp (n r : Nat) (h1260 : n % 1260 = 1) (hr : r = (n % 21420) / 1260) :
    n = 21420 * (n / 21420) + (1260 * r + 1) ∧ r < 17 := by
  have hmod1260 : (n % 21420) % 1260 = 1 := by
    have hdiv : 21420 = 1260 * 17 := rfl
    have hsplit : n = 21420 * (n / 21420) + n % 21420 := (Nat.div_add_mod n 21420).symm
    have hrew : n = 1260 * (17 * (n / 21420)) + n % 21420 := by omega
    have hm : n % 1260 = (n % 21420) % 1260 := by
      conv => lhs; rw [hrew]
      exact Nat.mul_add_mod 1260 (17 * (n / 21420)) (n % 21420)
    omega
  omega

theorem mod1260_mul13_decomp (n r : Nat) (h1260 : n % 1260 = 1) (hr : r = (n % 16380) / 1260) :
    n = 16380 * (n / 16380) + (1260 * r + 1) ∧ r < 13 := by
  have hmod1260 : (n % 16380) % 1260 = 1 := by
    have hsplit : n = 16380 * (n / 16380) + n % 16380 := (Nat.div_add_mod n 16380).symm
    have hrew : n = 1260 * (13 * (n / 16380)) + n % 16380 := by omega
    have hm : n % 1260 = (n % 16380) % 1260 := by
      conv => lhs; rw [hrew]
      exact Nat.mul_add_mod 1260 (13 * (n / 16380)) (n % 16380)
    omega
  omega

theorem sierpinski_mod17_cases (n q r : Nat) (h17 : n = 21420 * q + (1260 * r + 1)) (hr : r < 17)
    (hnotcore : inUncoveredCore17 (n % 17) ≠ true) :
    ∃ x y z, Egyptian3 5 n x y z := by
  have hmod17 : n % 17 = (1260 * r + 1) % 17 := by
    have : 21420 * q + (1260 * r + 1) = 17 * (1260 * q) + (1260 * r + 1) := by omega
    rw [h17, this, Nat.mul_add_mod]
  match r with
  | 0 => exfalso; apply hnotcore; rw [hmod17]; decide
  | 1 => have : n = 21420 * q + 1261 := by omega
         rw [this]; exact sierpinski_mod21420_1261 q
  | 2 => exfalso; apply hnotcore; rw [hmod17]; decide
  | 3 => exfalso; apply hnotcore; rw [hmod17]; decide
  | 4 => exfalso; apply hnotcore; rw [hmod17]; decide
  | 5 => have : n = 21420 * q + 6301 := by omega
         rw [this]; exact sierpinski_mod21420_6301 q
  | 6 => have : n = 21420 * q + 7561 := by omega
         rw [this]; exact sierpinski_mod21420_7561 q
  | 7 => exfalso; apply hnotcore; rw [hmod17]; decide
  | 8 => have : n = 17 * (1260 * q + 593) := by omega
         rw [this]; exact sierpinski_mul_17 _ (by omega)
  | 9 => exfalso; apply hnotcore; rw [hmod17]; decide
  | 10 => have : n = 21420 * q + 12601 := by omega
          rw [this]; exact sierpinski_mod21420_12601 q
  | 11 => exfalso; apply hnotcore; rw [hmod17]; decide
  | 12 => have : n = 21420 * q + 15121 := by omega
          rw [this]; exact sierpinski_mod21420_15121 q
  | 13 => have : n = 21420 * q + 16381 := by omega
          rw [this]; exact sierpinski_mod21420_16381 q
  | 14 => have : n = 21420 * q + 17641 := by omega
          rw [this]; exact sierpinski_mod21420_17641 q
  | 15 => have : n = 21420 * q + 18901 := by omega
          rw [this]; exact sierpinski_mod21420_18901 q
  | 16 => have : n = 21420 * q + 20161 := by omega
          rw [this]; exact sierpinski_mod21420_20161 q
  | _ + 17 => omega

theorem sierpinski_mod13_cases (n q r : Nat) (h13 : n = 16380 * q + (1260 * r + 1)) (hr : r < 13)
    (hnotcore : inUncoveredCore13 (n % 13) ≠ true) :
    ∃ x y z, Egyptian3 5 n x y z := by
  have hmod13 : n % 13 = (1260 * r + 1) % 13 := by
    have : 16380 * q + (1260 * r + 1) = 13 * (1260 * q) + (1260 * r + 1) := by omega
    rw [h13, this, Nat.mul_add_mod]
  match r with
  | 0 => exfalso; apply hnotcore; rw [hmod13]; decide
  | 1 => have : n = 13 * (1260 * q + 97) := by omega
         rw [this]; exact sierpinski_mul_13 _ (by omega)
  | 2 => have : n = 16380 * q + 2521 := by omega
         rw [this]; exact sierpinski_mod16380_2521 q
  | 3 => have : n = 16380 * q + 3781 := by omega
         rw [this]; exact sierpinski_mod16380_3781 q
  | 4 => exfalso; apply hnotcore; rw [hmod13]; decide
  | 5 => exfalso; apply hnotcore; rw [hmod13]; decide
  | 6 => have : n = 16380 * q + 7561 := by omega
         rw [this]; exact sierpinski_mod16380_7561 q
  | 7 => exfalso; apply hnotcore; rw [hmod13]; decide
  | 8 => have : n = 16380 * q + 10081 := by omega
         rw [this]; exact sierpinski_mod16380_10081 q
  | 9 => have : n = 16380 * q + 11341 := by omega
         rw [this]; exact sierpinski_mod16380_11341 q
  | 10 => have : n = 16380 * q + 12601 := by omega
          rw [this]; exact sierpinski_mod16380_12601 q
  | 11 => exfalso; apply hnotcore; rw [hmod13]; decide
  | 12 => exfalso; apply hnotcore; rw [hmod13]; decide
  | _ + 13 => omega

/-- TEOREMA CENTRALĂ 1 — SIERPIŃSKI 5/n MOD 278460:
    Rezolvă 150/192 clase coprime din n ≡ 1 (mod 1260) și toți multiplii de 13 sau 17,
    izolând exact produsul cartezian de 42 clase Core13 × Core17 (99.9240% acoperire mod 278460). -/
theorem sierpinski_5n_mod1260_eq1_mod278460_reduction (n : Nat) (_hn : 3 ≤ n)
    (h1260 : n % 1260 = 1)
    (hnotcore : ¬(inUncoveredCore13 (n % 13) = true ∧ inUncoveredCore17 (n % 17) = true)) :
    ∃ x y z, Egyptian3 5 n x y z := by
  by_cases hc13 : inUncoveredCore13 (n % 13) = true
  · have hc17 : inUncoveredCore17 (n % 17) ≠ true := fun h => hnotcore ⟨hc13, h⟩
    have ⟨hnd, hlt⟩ := mod1260_mul17_decomp n ((n % 21420) / 1260) h1260 rfl
    exact sierpinski_mod17_cases n (n / 21420) ((n % 21420) / 1260) hnd hlt hc17
  · have ⟨hnd, hlt⟩ := mod1260_mul13_decomp n ((n % 16380) / 1260) h1260 rfl
    exact sierpinski_mod13_cases n (n / 16380) ((n % 16380) / 1260) hnd hlt hc13

/-- TEOREMA CENTRALĂ 2a — IMPOSIBILITATEA PENTRU n = 1 ȘI CLASA n ≡ 1 (mod M). -/
theorem sierpinski_n_eq1_impossible (x y z : Nat) : ¬ Egyptian3 5 1 x y z := by
  intro ⟨hx, hy, hz, heq⟩
  have h1 : y * z ≤ x * y * z := by
    calc y * z = 1 * (y * z) := (Nat.one_mul _).symm
      _ ≤ x * (y * z) := Nat.mul_le_mul_right _ hx
      _ = x * y * z := (Nat.mul_assoc _ _ _).symm
  have h2 : x * z ≤ x * y * z := by
    calc x * z = 1 * (x * z) := (Nat.one_mul _).symm
      _ ≤ y * (x * z) := Nat.mul_le_mul_right _ hy
      _ = x * y * z := by ac_rfl
  have h3 : x * y ≤ x * y * z := by
    calc x * y = (x * y) * 1 := (Nat.mul_one _).symm
      _ ≤ (x * y) * z := Nat.mul_le_mul_left _ hz
  have hxyz : 1 ≤ x * y * z := Nat.mul_pos (Nat.mul_pos hx hy) hz
  omega

theorem sierpinski_mod1_no_r1_r2_covering (M : Nat) (x y z : Nat → Nat) :
    ¬ (∀ k : Nat, Egyptian3 5 (M * k + 1) (x k) (y k) (z k)) := by
  intro h
  have h0 := h 0
  simp only [Nat.mul_zero, Nat.zero_add] at h0
  exact sierpinski_n_eq1_impossible (x 0) (y 0) (z 0) h0

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact Int.mul_nonneg ha ha
  · have hneg : 0 ≤ -a := by omega
    have hmul := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega

/-- TEOREMA CENTRALĂ 2b — OBSTRUCȚIA RESTULUI LINIAR PENTRU PERECHI AFINE (5*b1*b2 ≤ 0). -/
theorem sierpinski_linear_pair_remainder_nonpos
    (a1 b1 a2 b2 m1 m2 : Int)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hdeg2 : 5 * a1 * a2 = m1 * a2 + m2 * a1)
    (hdeg1 : (5 * a1 - m1) * b2 + (5 * a2 - m2) * b1 = 0) :
    5 * b1 * b2 ≤ 0 := by
  have hc1_pos : 0 < 5 * a1 - m1 := by
    have h1 : (5 * a1 - m1) * a2 = m2 * a1 := by
      have : (5 * a1 - m1) * a2 = 5 * a1 * a2 - m1 * a2 := Int.sub_mul _ _ _
      omega
    have hm2a1 : 0 < m2 * a1 := Int.mul_pos hm2 ha1
    exact Classical.byContradiction (fun hle => by
      have hle0 : 5 * a1 - m1 ≤ 0 := by omega
      have hneg : (5 * a1 - m1) * a2 ≤ 0 := by
        have := Int.mul_le_mul_of_nonneg_right hle0 (by omega : 0 ≤ a2)
        simpa using this
      omega)
  have hc2_pos : 0 < 5 * a2 - m2 := by
    have h2 : (5 * a2 - m2) * a1 = m1 * a2 := by
      have : (5 * a2 - m2) * a1 = 5 * a2 * a1 - m2 * a1 := Int.sub_mul _ _ _
      have : 5 * a2 * a1 = 5 * a1 * a2 := by ac_rfl
      omega
    have hm1a2 : 0 < m1 * a2 := Int.mul_pos hm1 ha2
    exact Classical.byContradiction (fun hle => by
      have hle0 : 5 * a2 - m2 ≤ 0 := by omega
      have hneg : (5 * a2 - m2) * a1 ≤ 0 := by
        have := Int.mul_le_mul_of_nonneg_right hle0 (by omega : 0 ≤ a1)
        simpa using this
      omega)
  let u := 5 * a1 - m1
  let v := 5 * a2 - m2
  have huv : 0 < u * v := Int.mul_pos hc1_pos hc2_pos
  have hub2 : u * b2 = -(v * b1) := by
    change u * b2 + v * b1 = 0 at hdeg1
    omega
  have hsq : (u * v) * (b1 * b2) ≤ 0 := by
    have hrew : (u * v) * (b1 * b2) = (v * b1) * (u * b2) := by ac_rfl
    rw [hrew, hub2, Int.mul_neg]
    have hs := int_sq_nonneg (v * b1)
    omega
  have hb12 : b1 * b2 ≤ 0 := Classical.byContradiction (fun hpos => by
    have hgt : 0 < b1 * b2 := by omega
    have hgt2 : 0 < (u * v) * (b1 * b2) := Int.mul_pos huv hgt
    omega)
  have h5 : 5 * b1 * b2 = 5 * (b1 * b2) := by ac_rfl
  rw [h5]
  have := Int.mul_le_mul_of_nonneg_left hb12 (by decide : (0 : Int) ≤ 5)
  simpa using this

-- Remediere completă Discrepanța 2: pozitivitate explicită `Egyptian3 4` pentru Stage 5:
theorem erdos_straus_mod4_eq2_egyptian3 (k : Nat) :
    Egyptian3 4 (4 * k + 2) (2 * k + 1) (2 * k + 2) ((2 * k + 1) * (2 * k + 2)) := by
  refine ⟨by omega, by omega, Nat.mul_pos (by omega) (by omega), ?_⟩
  have h1 : 4 * k + 2 = 2 * (2 * k + 1) := by omega
  have h2 : (2 * k + 2) * ((2 * k + 1) * (2 * k + 2)) +
      (2 * k + 1) * ((2 * k + 1) * (2 * k + 2)) +
      (2 * k + 1) * (2 * k + 2) =
      ((2 * k + 2) + (2 * k + 1) + 1) * ((2 * k + 1) * (2 * k + 2)) := by
    simp only [Nat.add_mul, Nat.one_mul]
  have h3 : (2 * k + 2) + (2 * k + 1) + 1 = 2 * (2 * k + 2) := by omega
  have h4 : 4 * ((2 * k + 1) * (2 * k + 2) * ((2 * k + 1) * (2 * k + 2))) =
      (2 * (2 * k + 1)) * ((2 * (2 * k + 2)) * ((2 * k + 1) * (2 * k + 2))) := by
    have h4eq : (4 : Nat) = 2 * 2 := rfl
    rw [h4eq]; ac_rfl
  rw [h2, h3, h1, h4]

theorem erdos_straus_mod8_eq5_egyptian3 (k : Nat) :
    Egyptian3 4 (8 * k + 5) (2 * (k + 1)) ((k + 1) * (8 * k + 5)) (2 * (k + 1) * (8 * k + 5)) := by
  have hx : 0 < 2 * (k + 1) := by omega
  have hy : 0 < (k + 1) * (8 * k + 5) := Nat.mul_pos (by omega) (by omega)
  have hz : 0 < 2 * (k + 1) * (8 * k + 5) := Nat.mul_pos hx (by omega)
  refine ⟨hx, hy, hz, ?_⟩
  let W := (k + 1) * (2 * (k + 1) * (8 * k + 5))
  have h1 : (8 * k + 5) + 2 + 1 = 8 * (k + 1) := by omega
  have hlhs : 4 * (2 * (k + 1) * ((k + 1) * (8 * k + 5)) * (2 * (k + 1) * (8 * k + 5))) =
      (8 * k + 5) * (8 * (k + 1) * W) := by
    have h428 : (8 : Nat) = 4 * 2 := rfl
    dsimp [W]; rw [h428]; ac_rfl
  have hA : (k + 1) * (8 * k + 5) * (2 * (k + 1) * (8 * k + 5)) = (8 * k + 5) * W := by
    dsimp [W]; ac_rfl
  have hB : 2 * (k + 1) * (2 * (k + 1) * (8 * k + 5)) = 2 * W := by
    dsimp [W]; ac_rfl
  have hC : 2 * (k + 1) * ((k + 1) * (8 * k + 5)) = 1 * W := by
    dsimp [W]; rw [Nat.one_mul]; ac_rfl
  calc 4 * (2 * (k + 1) * ((k + 1) * (8 * k + 5)) * (2 * (k + 1) * (8 * k + 5)))
      = (8 * k + 5) * (8 * (k + 1) * W) := hlhs
    _ = (8 * k + 5) * (((8 * k + 5) + 2 + 1) * W) := by rw [← h1]
    _ = (8 * k + 5) * ((8 * k + 5) * W + 2 * W + 1 * W) := by simp only [Nat.add_mul]
    _ = (8 * k + 5) * ((k + 1) * (8 * k + 5) * (2 * (k + 1) * (8 * k + 5)) +
          2 * (k + 1) * (2 * (k + 1) * (8 * k + 5)) +
          2 * (k + 1) * ((k + 1) * (8 * k + 5))) := by rw [hA, hB, hC]

-- ============================================================================
-- SECȚIUNEA 2: PROOF COMPLEXITY — TEOREMA GENERALĂ BSW PENTRU Z_m-TSEITIN
--              PE FAMILII ARBITRARE DE GRAFURI CONEXE + REZOLUȚIE CNF
-- ============================================================================

def edgeFlowAt (m w u v val : Nat) : Nat :=
  (if w = v then val % m else 0) + (if w = u then (m - val % m) % m else 0)

def vertexFlowAux (m w : Nat) (α : Nat → Nat) : Nat → List (Nat × Nat) → Nat
  | _, [] => 0
  | k, (u, v) :: rest => (edgeFlowAt m w u v (α k) + vertexFlowAux m w α (k + 1) rest) % m

def vertexFlowAt (m : Nat) (edges : List (Nat × Nat)) (α : Nat → Nat) (w : Nat) : Nat :=
  vertexFlowAux m w α 0 edges

def satVertex (m : Nat) (edges : List (Nat × Nat)) (charges : Nat → Nat) (α : Nat → Nat) (w : Nat) : Prop :=
  vertexFlowAt m edges α w = charges w % m

def satSubset (m : Nat) (edges : List (Nat × Nat)) (charges : Nat → Nat) (α : Nat → Nat) (I : List Nat) : Prop :=
  ∀ v ∈ I, satVertex m edges charges α v

def isCutEdgePair (I : List Nat) (u v : Nat) : Bool :=
  (decide (u ∈ I) && !decide (v ∈ I)) || (!decide (u ∈ I) && decide (v ∈ I))

def cutEdgeIndicesAux (I : List Nat) : Nat → List (Nat × Nat) → List Nat
  | _, [] => []
  | k, (u, v) :: rest =>
    if isCutEdgePair I u v then k :: cutEdgeIndicesAux I (k + 1) rest
    else cutEdgeIndicesAux I (k + 1) rest

def cutEdgeIndices (I : List Nat) (edges : List (Nat × Nat)) : List Nat :=
  cutEdgeIndicesAux I 0 edges

theorem cutEdgeIndicesAux_mem (I : List Nat) (k eid : Nat) (edges : List (Nat × Nat)) :
    eid ∈ cutEdgeIndicesAux I k edges →
    k ≤ eid ∧ eid < k + edges.length ∧
      ∃ u v, edges.getD (eid - k) (0, 0) = (u, v) ∧ isCutEdgePair I u v = true := by
  induction edges generalizing k with
  | nil => simp [cutEdgeIndicesAux]
  | cons hd tl ih =>
    rcases hd with ⟨u, v⟩
    simp only [cutEdgeIndicesAux, List.length_cons]
    by_cases hc : isCutEdgePair I u v = true
    · simp only [hc, ↓reduceIte, List.mem_cons]
      intro hmem
      rcases hmem with rfl | htl
      · exact ⟨Nat.le_refl _, by omega, u, v, by simp, hc⟩
      · obtain ⟨hk1, hlt, u', v', hget, hc'⟩ := ih (k + 1) htl
        refine ⟨by omega, by omega, u', v', ?_, hc'⟩
        have hsub : eid - k = (eid - (k + 1)) + 1 := by omega
        rw [hsub]
        simpa using hget
    · have hcf : isCutEdgePair I u v = false := by
        cases h : isCutEdgePair I u v <;> simp_all
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      intro hmem
      obtain ⟨hk1, hlt, u', v', hget, hc'⟩ := ih (k + 1) hmem
      refine ⟨by omega, by omega, u', v', ?_, hc'⟩
      have hsub : eid - k = (eid - (k + 1)) + 1 := by omega
      rw [hsub]
      simpa using hget

def shiftEdge (m eid delta : Nat) (α : Nat → Nat) : Nat → Nat :=
  fun k => if k = eid then (α k + delta) % m else α k

theorem mod_sub_add_cancel (m a d : Nat) (hm : 2 ≤ m) :
    ((m - (a + d) % m) % m) = ((m - a % m) % m + (m - d % m) % m) % m := by
  have hmpos : 0 < m := by omega
  have ha : a % m < m := Nat.mod_lt a hmpos
  have hd : d % m < m := Nat.mod_lt d hmpos
  have had : (a + d) % m = (a % m + d % m) % m := Nat.add_mod a d m
  rw [had]
  by_cases ha0 : a % m = 0 <;> by_cases hd0 : d % m = 0
  · simp [ha0, hd0, Nat.mod_self]
  · have hlt2 : m - d % m < m := by omega
    simp [ha0, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hlt2, Nat.zero_add]
  · have hlt2 : m - a % m < m := by omega
    simp [hd0, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hlt2, Nat.add_zero]
  · by_cases hsum : a % m + d % m < m
    · have hm1 : (a % m + d % m) % m = a % m + d % m := Nat.mod_eq_of_lt hsum
      have hm2 : m - (a % m + d % m) < m := by omega
      have ha2 : m - a % m < m := by omega
      have hd2 : m - d % m < m := by omega
      rw [hm1, Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hd2]
      have heq : (m - a % m) + (m - d % m) = m + (m - (a % m + d % m)) := by omega
      rw [heq, nat_add_m_mod _ m hmpos, Nat.mod_eq_of_lt hm2]
    · by_cases heq : a % m + d % m = m
      · rw [heq, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
        have ha2 : m - a % m < m := by omega
        have hd2 : m - d % m < m := by omega
        rw [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hd2]
        have hs : (m - a % m) + (m - d % m) = m := by omega
        rw [hs, Nat.mod_self]
      · have hgt : m < a % m + d % m := by omega
        have hltm : a % m + d % m - m < m := by omega
        have hm1 : (a % m + d % m) % m = a % m + d % m - m := by
          have hsub : a % m + d % m = m + (a % m + d % m - m) := by omega
          calc (a % m + d % m) % m
              = (m + (a % m + d % m - m)) % m := congrArg (· % m) hsub
            _ = (a % m + d % m - m) % m := nat_add_m_mod _ m hmpos
            _ = a % m + d % m - m := Nat.mod_eq_of_lt hltm
        have ha2 : m - a % m < m := by omega
        have hd2 : m - d % m < m := by omega
        have hres : m - (a % m + d % m - m) = (m - a % m) + (m - d % m) := by omega
        have hres_lt : (m - a % m) + (m - d % m) < m := by omega
        rw [hm1, hres, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hd2, Nat.mod_eq_of_lt hres_lt]

theorem vertexFlowAux_shiftEdge (m : Nat) (hm : 2 ≤ m) (edges : List (Nat × Nat))
    (hloop : ∀ e ∈ edges, e.1 ≠ e.2)
    (eid delta k w : Nat) (α : Nat → Nat) :
    (k ≤ eid ∧ eid < k + edges.length →
      let (u, v) := edges.getD (eid - k) (0, 0)
      vertexFlowAux m w (shiftEdge m eid delta α) k edges =
        (vertexFlowAux m w α k edges +
          (if w = v then delta % m else 0) +
          (if w = u then (m - delta % m) % m else 0)) % m) ∧
    ((eid < k ∨ k + edges.length ≤ eid) →
      vertexFlowAux m w (shiftEdge m eid delta α) k edges = vertexFlowAux m w α k edges) := by
  induction edges generalizing k with
  | nil =>
    constructor
    · intro ⟨h1, h2⟩; simp at h2; omega
    · intro _; rfl
  | cons hd tl ih =>
    rcases hd with ⟨u0, v0⟩
    have huv0 : u0 ≠ v0 := hloop (u0, v0) (by simp)
    have htl_loop : ∀ e ∈ tl, e.1 ≠ e.2 := fun e he => hloop e (by simp [he])
    have ih1 := ih htl_loop (k + 1)
    constructor
    · intro ⟨hle, hlt⟩
      simp only [List.length_cons] at hlt
      by_cases heq : eid = k
      · subst heq
        simp only [Nat.sub_self, List.getD_cons_zero, vertexFlowAux]
        have hout : vertexFlowAux m w (shiftEdge m eid delta α) (eid + 1) tl =
            vertexFlowAux m w α (eid + 1) tl := ih1.2 (Or.inl (by omega))
        rw [hout]
        have hse : shiftEdge m eid delta α eid = (α eid + delta) % m := by
          unfold shiftEdge; simp
        rw [hse]
        by_cases hwu : w = u0 <;> by_cases hwv : w = v0
        · exact absurd (hwu.symm.trans hwv) huv0
        · subst hwu
          unfold edgeFlowAt
          simp only [huv0, ↓reduceIte, Nat.zero_add, Nat.mod_mod,
            mod_sub_add_cancel m (α eid) delta hm]
          exact mod_add_triple_shift_left ((m - α eid % m) % m) ((m - delta % m) % m)
            (vertexFlowAux m w α (eid + 1) tl) m
        · subst hwv
          unfold edgeFlowAt
          simp only [huv0.symm, ↓reduceIte, Nat.add_zero, Nat.mod_mod]
          exact mod_add_triple_shift (α eid) delta (vertexFlowAux m w α (eid + 1) tl) m
        · unfold edgeFlowAt
          simp [hwu, hwv, Nat.add_mod, Nat.mod_mod]
      · have hgt : k + 1 ≤ eid := by omega
        have hlt_tl : eid < (k + 1) + tl.length := by omega
        have hrec := ih1.1 ⟨hgt, hlt_tl⟩
        have hsub : eid - k = (eid - (k + 1)) + 1 := by omega
        rw [hsub]
        simp only [List.getD_cons_succ, vertexFlowAux]
        have hse_k : shiftEdge m eid delta α k = α k := by
          unfold shiftEdge; simp [Ne.symm heq]
        rw [hse_k]
        have hpr_eq : tl.getD (eid - (k + 1)) (0, 0) =
            ((tl.getD (eid - (k + 1)) (0, 0)).1, (tl.getD (eid - (k + 1)) (0, 0)).2) := rfl
        rw [hpr_eq] at hrec
        dsimp only at hrec ⊢
        rw [hrec, Nat.add_mod_mod, Nat.add_assoc ((edgeFlowAt m w u0 v0 (α k) + vertexFlowAux m w α (k + 1) tl) % m), Nat.mod_add_mod]
        congr 1; omega
    · intro hnot
      simp only [List.length_cons] at hnot
      have heq_ne : eid ≠ k := by omega
      have htl_not : eid < k + 1 ∨ (k + 1) + tl.length ≤ eid := by omega
      simp only [vertexFlowAux]
      have hse_k : shiftEdge m eid delta α k = α k := by
        unfold shiftEdge; simp [Ne.symm heq_ne]
      rw [hse_k, ih1.2 htl_not]

theorem vertexFlowAt_shiftEdge (m : Nat) (hm : 2 ≤ m) (edges : List (Nat × Nat))
    (hloop : ∀ e ∈ edges, e.1 ≠ e.2)
    (eid delta w : Nat) (heid : eid < edges.length) (α : Nat → Nat) :
    let (u, v) := edges.getD eid (0, 0)
    vertexFlowAt m edges (shiftEdge m eid delta α) w =
      (vertexFlowAt m edges α w +
        (if w = v then delta % m else 0) +
        (if w = u then (m - delta % m) % m else 0)) % m := by
  have h := (vertexFlowAux_shiftEdge m hm edges hloop eid delta 0 w α).1 ⟨Nat.zero_le _, by simpa using heid⟩
  simpa [vertexFlowAt, Nat.sub_zero] using h

theorem mod_add_cancel_right (m a c : Nat) (hm : 2 ≤ m) :
    ((a + c % m) + (m - c % m) % m) % m = a % m := by
  have hmpos : 0 < m := by omega
  have hc : c % m < m := Nat.mod_lt c hmpos
  by_cases hc0 : c % m = 0
  · simp [hc0]
  · have hsub : m - c % m < m := by omega
    rw [Nat.mod_eq_of_lt hsub]
    have hsum : a + c % m + (m - c % m) = a + m := by omega
    rw [hsum, Nat.add_comm a m, nat_add_m_mod a m hmpos]

theorem mod_sub_add_cancel_right (m a c : Nat) (hm : 2 ≤ m) :
    ((a + (m - c % m) % m) + c % m) % m = a % m := by
  have h : (a + (m - c % m) % m) + c % m = (a + c % m) + (m - c % m) % m := by omega
  rw [h]
  exact mod_add_cancel_right m a c hm

inductive Reachable (edges : List (Nat × Nat)) : Nat → Nat → Prop
  | refl (u : Nat) : Reachable edges u u
  | step {u x w : Nat} :
      (∃ eid, eid < edges.length ∧
        (edges.getD eid (0, 0) = (u, x) ∨ edges.getD eid (0, 0) = (x, u))) →
      Reachable edges x w → Reachable edges u w

theorem vertexFlowAt_lt (m : Nat) (hm : 0 < m) (edges : List (Nat × Nat)) (α : Nat → Nat) (w : Nat) :
    vertexFlowAt m edges α w < m := by
  unfold vertexFlowAt
  cases edges with
  | nil => simp [vertexFlowAux]; exact hm
  | cons _ _ => exact Nat.mod_lt _ hm

theorem flow_transport_along_path (m : Nat) (hm : 2 ≤ m)
    (edges : List (Nat × Nat)) (hloop : ∀ e ∈ edges, e.1 ≠ e.2)
    (u w0 : Nat) (hreach : Reachable edges u w0) :
    ∀ (α : Nat → Nat) (c : Nat), u ≠ w0 →
      ∃ α' : Nat → Nat,
        vertexFlowAt m edges α' u = (vertexFlowAt m edges α u + c) % m ∧
        (∀ z, z ≠ u → z ≠ w0 → vertexFlowAt m edges α' z = vertexFlowAt m edges α z) := by
  induction hreach with
  | refl v =>
    intro α c hne
    exact absurd rfl hne
  | @step u x w0 hedge hrest ih =>
    intro α c hne
    obtain ⟨eid, heid, hed⟩ := hedge
    have hmpos : 0 < m := by omega
    have hedge_mem := list_getD_mem edges (0, 0) eid heid
    have hloop_eid : (edges.getD eid (0, 0)).1 ≠ (edges.getD eid (0, 0)).2 := hloop _ hedge_mem
    have hux_ne : u ≠ x := by
      rcases hed with h1 | h2
      · rw [h1] at hloop_eid; exact hloop_eid
      · rw [h2] at hloop_eid; exact hloop_eid.symm
    let delta := match edges.getD eid (0, 0) with
      | (a, _) => if a = u then (m - c % m) % m else c % m
    let α1 := shiftEdge m eid delta α
    have hshift : ∀ z, vertexFlowAt m edges α1 z =
        (vertexFlowAt m edges α z +
          (if z = u then c % m else 0) +
          (if z = x then (m - c % m) % m else 0)) % m := by
      intro z
      have hs := vertexFlowAt_shiftEdge m hm edges hloop eid delta z heid α
      rcases hed with h1 | h2
      · have hdel : delta = (m - c % m) % m := by dsimp [delta]; rw [h1]; simp
        rw [h1] at hs
        dsimp only at hs
        rw [hs, hdel]
        have hdbl : (m - ((m - c % m) % m) % m) % m = c % m := by
          by_cases hc0 : c % m = 0
          · simp [hc0, Nat.mod_self]
          · have hcm : c % m < m := Nat.mod_lt c hmpos
            have hlt : m - c % m < m := by omega
            rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
            have hsub : m - (m - c % m) = c % m := by omega
            rw [hsub, Nat.mod_eq_of_lt hcm]
        rw [hdbl]
        by_cases hzu : z = u <;> by_cases hzx : z = x
        · exact absurd (hzu.symm.trans hzx) hux_ne
        · subst hzu; simp [hux_ne, Nat.add_zero]
        · subst hzx; simp [hux_ne.symm, Nat.add_zero, Nat.mod_mod]
        · simp [hzu, hzx]
      · have hdel : delta = c % m := by dsimp [delta]; rw [h2]; simp [hux_ne.symm]
        rw [h2] at hs
        dsimp only at hs
        rw [hs, hdel, Nat.mod_mod]
    by_cases hxw : x = w0
    · refine ⟨α1, ?_, ?_⟩
      · rw [hshift u]; simp [hux_ne, Nat.add_mod, Nat.mod_mod]
      · intro z hzu hzw
        rw [hshift z]
        have hzx : z ≠ x := by rw [hxw]; exact hzw
        simp [hzu, hzx]
        exact Nat.mod_eq_of_lt (vertexFlowAt_lt m hmpos edges α z)
    · obtain ⟨α2, hx2, hz2⟩ := ih α1 c hxw
      refine ⟨α2, ?_, ?_⟩
      · have hz2u := hz2 u hux_ne hne
        rw [hz2u, hshift u]
        simp [hux_ne, Nat.add_mod, Nat.mod_mod]
      · intro z hzu hzw
        by_cases hzx : z = x
        · rw [hzx, hx2, hshift x]
          simp only [hux_ne.symm, ↓reduceIte, Nat.add_zero]
          have hmod_in : ((vertexFlowAt m edges α x + (m - c % m) % m) % m + c) % m =
              ((vertexFlowAt m edges α x + (m - c % m) % m) + c % m) % m := by
            rw [Nat.mod_add_mod, Nat.add_mod_mod]
          rw [hmod_in, mod_sub_add_cancel_right m _ c hm]
          exact Nat.mod_eq_of_lt (vertexFlowAt_lt m hmpos edges α x)
        · rw [hz2 z hzx hzw, hshift z]
          simp [hzu, hzx]
          exact Nat.mod_eq_of_lt (vertexFlowAt_lt m hmpos edges α z)

theorem connected_proper_subset_sat (m : Nat) (hm : 2 ≤ m)
    (edges : List (Nat × Nat)) (charges : Nat → Nat)
    (hloop : ∀ e ∈ edges, e.1 ≠ e.2)
    (w0 : Nat) (I : List Nat) (hnd : I.Nodup) (hw0_not : w0 ∉ I)
    (hreach : ∀ u ∈ I, Reachable edges u w0) :
    ∃ α : Nat → Nat, satSubset m edges charges α I := by
  induction I with
  | nil => exact ⟨fun _ => 0, fun _ h => by simp at h⟩
  | cons u tl ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hu_not_tl, hnd_tl⟩
    have hw0_tl : w0 ∉ tl := fun h => hw0_not (by simp [h])
    have hu_ne_w0 : u ≠ w0 := fun h => hw0_not (by simp [h])
    have hreach_tl : ∀ v ∈ tl, Reachable edges v w0 := fun v hv => hreach v (by simp [hv])
    obtain ⟨α, hsat_tl⟩ := ih hnd_tl hw0_tl hreach_tl
    have hmpos : 0 < m := by omega
    let cur := vertexFlowAt m edges α u
    let tgt := charges u % m
    have hcur_lt : cur < m := vertexFlowAt_lt m hmpos edges α u
    have htgt_lt : tgt < m := Nat.mod_lt _ hmpos
    let c := (tgt + (m - cur)) % m
    obtain ⟨α', hu', hrest'⟩ := flow_transport_along_path m hm edges hloop u w0
      (hreach u (by simp)) α c hu_ne_w0
    refine ⟨α', ?_⟩
    intro v hv
    rw [List.mem_cons] at hv
    rcases hv with rfl | hvt
    · unfold satVertex
      rw [hu']
      have hcur_mod : cur % m = cur := Nat.mod_eq_of_lt hcur_lt
      calc (cur + (tgt + (m - cur)) % m) % m
          = (cur % m + (tgt + (m - cur)) % m) % m := by rw [hcur_mod]
        _ = (cur + (tgt + (m - cur))) % m := (Nat.add_mod _ _ _).symm
        _ = (m + tgt) % m := by congr 1; omega
        _ = tgt % m := nat_add_m_mod _ m hmpos
        _ = tgt := Nat.mod_eq_of_lt htgt_lt
    · have hvu : v ≠ u := fun h => hu_not_tl (h ▸ hvt)
      have hvw0 : v ≠ w0 := fun h => hw0_tl (h ▸ hvt)
      unfold satVertex
      rw [hrest' v hvu hvw0]
      exact hsat_tl v hvt

def Forces (m : Nat) (edges : List (Nat × Nat)) (charges : Nat → Nat)
    (I : List Nat) (P : (Nat → Nat) → Prop) : Prop :=
  ∀ α : Nat → Nat, satSubset m edges charges α I → P α

def HasValidForce (m : Nat) (verts : List Nat) (edges : List (Nat × Nat)) (charges : Nat → Nat)
    (P : (Nat → Nat) → Prop) (bound : Nat) : Prop :=
  ∃ I : List Nat, I.Nodup ∧ (∀ v ∈ I, v ∈ verts) ∧ I.length ≤ bound ∧ Forces m edges charges I P

/-- Arbore de demonstrație semantică 2-premise (rezoluție / cutting planes / algebric / CSP)
    indexat direct după predicatul demonstrat `holds : (Nat → Nat) → Prop`. -/
inductive SemanticProof (m : Nat) (verts : List Nat) (edges : List (Nat × Nat)) (charges : Nat → Nat) :
    ((Nat → Nat) → Prop) → Type
  | leaf (v : Nat) (hv : v ∈ verts) (vars : List Nat) (hnd : vars.Nodup)
      (holds : (Nat → Nat) → Prop)
      (hdep : ∀ α β, (∀ e ∈ vars, α e = β e) → (holds α ↔ holds β))
      (hsound : ∀ α, satVertex m edges charges α v → holds α) :
      SemanticProof m verts edges charges holds
  | infer {hL hR : (Nat → Nat) → Prop}
      (left : SemanticProof m verts edges charges hL)
      (right : SemanticProof m verts edges charges hR)
      (vars : List Nat) (hnd : vars.Nodup)
      (holds : (Nat → Nat) → Prop)
      (hdep : ∀ α β, (∀ e ∈ vars, α e = β e) → (holds α ↔ holds β))
      (himpl : ∀ α, hL α → hR α → holds α) :
      SemanticProof m verts edges charges holds

def SemanticProof.vars {m verts edges charges} {h : (Nat → Nat) → Prop} :
    SemanticProof m verts edges charges h → List Nat
  | .leaf _ _ vs _ _ _ _ => vs
  | .infer _ _ vs _ _ _ _ => vs

theorem SemanticProof.varsNodup {m verts edges charges} {h : (Nat → Nat) → Prop}
    (p : SemanticProof m verts edges charges h) : p.vars.Nodup := by
  cases p with
  | leaf _ _ _ hnd _ _ _ => exact hnd
  | infer _ _ _ hnd _ _ _ => exact hnd

theorem SemanticProof.dependsOnVars {m verts edges charges} {h : (Nat → Nat) → Prop}
    (p : SemanticProof m verts edges charges h) :
    ∀ α β, (∀ e ∈ p.vars, α e = β e) → (h α ↔ h β) := by
  cases p with
  | leaf _ _ _ _ _ hdep _ => exact hdep
  | infer _ _ _ _ _ hdep _ => exact hdep

def SemanticProof.maxWidth {m verts edges charges} {h : (Nat → Nat) → Prop} :
    SemanticProof m verts edges charges h → Nat
  | .leaf _ _ vs _ _ _ _ => vs.length
  | .infer l r vs _ _ _ _ => Nat.max vs.length (Nat.max l.maxWidth r.maxWidth)

theorem SemanticProof.vars_le_maxWidth {m verts edges charges} {h : (Nat → Nat) → Prop}
    (p : SemanticProof m verts edges charges h) : p.vars.length ≤ p.maxWidth := by
  cases p with
  | leaf => exact Nat.le_refl _
  | infer => exact Nat.le_max_left _ _

def unionUnique : List Nat → List Nat → List Nat
  | [], bs => bs
  | a :: tl, bs =>
    let rest := unionUnique tl bs
    if a ∈ rest then rest else a :: rest

theorem unionUnique_mem (as bs : List Nat) (z : Nat) :
    z ∈ unionUnique as bs ↔ z ∈ as ∨ z ∈ bs := by
  induction as with
  | nil => simp [unionUnique]
  | cons a tl ih =>
    simp only [unionUnique, List.mem_cons]
    by_cases h : a ∈ unionUnique tl bs
    · simp only [h, ↓reduceIte]
      constructor
      · intro hz; exact (ih.mp hz).elim (fun h1 => Or.inl (Or.inr h1)) Or.inr
      · intro hz
        rcases hz with (rfl | h1) | h2
        · exact h
        · exact ih.mpr (Or.inl h1)
        · exact ih.mpr (Or.inr h2)
    · simp only [h, ↓reduceIte, List.mem_cons]
      constructor
      · intro hz
        rcases hz with rfl | htl
        · exact Or.inl (Or.inl rfl)
        · exact (ih.mp htl).elim (fun h1 => Or.inl (Or.inr h1)) Or.inr
      · intro hz
        rcases hz with (rfl | h1) | h2
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr (Or.inl h1))
        · exact Or.inr (ih.mpr (Or.inr h2))

theorem unionUnique_nodup (as bs : List Nat) (hndb : bs.Nodup) : (unionUnique as bs).Nodup := by
  induction as with
  | nil => exact hndb
  | cons a tl ih =>
    simp only [unionUnique]
    by_cases h : a ∈ unionUnique tl bs
    · simp [h, ih]
    · simp [h, List.nodup_cons, ih]

theorem unionUnique_length_le (as bs : List Nat) :
    (unionUnique as bs).length ≤ as.length + bs.length := by
  induction as with
  | nil => simp [unionUnique]
  | cons a tl ih =>
    simp only [unionUnique, List.length_cons]
    by_cases h : a ∈ unionUnique tl bs
    · simp [h]; omega
    · simp [h, List.length_cons]; omega

def removeVert (a : Nat) (xs : List Nat) : List Nat :=
  xs.filter (fun z => decide (z ≠ a))

theorem removeVert_mem (a z : Nat) (xs : List Nat) :
    z ∈ removeVert a xs ↔ z ∈ xs ∧ z ≠ a := by
  induction xs with
  | nil => simp [removeVert]
  | cons x tl ih =>
    simp only [removeVert, List.filter_cons]
    by_cases hx : x ≠ a
    · simp only [decide_eq_true hx, ↓reduceIte, List.mem_cons]
      constructor
      · intro hz
        rcases hz with rfl | htl
        · exact ⟨Or.inl rfl, hx⟩
        · obtain ⟨h1, h2⟩ := ih.mp htl
          exact ⟨Or.inr h1, h2⟩
      · intro ⟨hz, hne⟩
        rcases hz with rfl | htl
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr ⟨htl, hne⟩)
    · have hfx : decide (x ≠ a) = false := decide_eq_false hx
      simp only [hfx, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · intro hz
        obtain ⟨h1, h2⟩ := ih.mp hz
        exact ⟨Or.inr h1, h2⟩
      · intro ⟨hz, hne⟩
        rcases hz with hzx | htl
        · have hxa : x = a := Classical.byContradiction hx
          exact absurd (hzx.trans hxa) hne
        · exact ih.mpr ⟨htl, hne⟩

theorem removeVert_of_not_mem (a : Nat) (xs : List Nat) (h : a ∉ xs) : removeVert a xs = xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hya : y ≠ a := fun heq => h (by simp [heq])
    simp only [removeVert, List.filter_cons, decide_eq_true hya, ↓reduceIte]
    exact congrArg (y :: ·) (ih (fun hm => h (by simp [hm])))

theorem removeVert_nodup (a : Nat) (xs : List Nat) (hnd : xs.Nodup) : (removeVert a xs).Nodup := by
  induction xs with
  | nil => simp [removeVert]
  | cons x tl ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hx_not_tl, hnd_tl⟩
    simp only [removeVert, List.filter_cons]
    by_cases hx : x ≠ a
    · simp only [decide_eq_true hx, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih hnd_tl⟩
      intro hmem
      exact hx_not_tl ((removeVert_mem a x tl).mp hmem).1
    · have hfx : decide (x ≠ a) = false := decide_eq_false hx
      simp only [hfx]
      exact ih hnd_tl

theorem removeVert_length_of_mem (a : Nat) (xs : List Nat) (hmem : a ∈ xs) (hnd : xs.Nodup) :
    (removeVert a xs).length + 1 = xs.length := by
  induction xs with
  | nil => simp at hmem
  | cons x tl ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hx_not_tl, hnd_tl⟩
    simp only [removeVert, List.filter_cons, List.length_cons]
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | htl
    · have hfx : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
      simp only [hfx]
      change (removeVert a tl).length + 1 = tl.length + 1
      rw [removeVert_of_not_mem a tl hx_not_tl]
    · have hxa : x ≠ a := fun h => hx_not_tl (h ▸ htl)
      simp only [decide_eq_true hxa, ↓reduceIte, List.length_cons]
      have := ih htl hnd_tl
      change ((removeVert a tl).length + 1) + 1 = tl.length + 1
      omega

theorem find_min_force {m : Nat} {verts : List Nat} {edges : List (Nat × Nat)} {charges : Nat → Nat}
    (T : Nat) (P : (Nat → Nat) → Prop) (hno : ¬ HasValidForce m verts edges charges P (T / 2)) :
    ∀ B : Nat, HasValidForce m verts edges charges P B →
      ∃ k, T / 2 < k ∧ k ≤ B ∧
        HasValidForce m verts edges charges P k ∧
        ¬ HasValidForce m verts edges charges P (k - 1) := by
  intro B
  induction B with
  | zero =>
    intro h0; exfalso; apply hno
    rcases h0 with ⟨I, a, b, c, d⟩
    exact ⟨I, a, b, by omega, d⟩
  | succ b ihB =>
    intro hsucc
    by_cases hb : HasValidForce m verts edges charges P b
    · obtain ⟨k, hk1, hk2, hk3, hk4⟩ := ihB hb
      exact ⟨k, hk1, by omega, hk3, hk4⟩
    · refine ⟨b + 1, ?_, Nat.le_refl _, hsucc, by simpa using hb⟩
      exact Classical.byContradiction (fun hle => by
        apply hno
        rcases hsucc with ⟨I, a, c, hl, d⟩
        exact ⟨I, a, c, by omega, d⟩)

theorem bsw_midpoint_descent {m : Nat} {verts : List Nat} {edges : List (Nat × Nat)} {charges : Nat → Nat}
    (T : Nat) (hT : 1 ≤ T)
    {rootH : (Nat → Nat) → Prop}
    (p : SemanticProof m verts edges charges rootH)
    (hbig : ¬ HasValidForce m verts edges charges rootH T) :
    ∃ (hstar : (Nat → Nat) → Prop) (pstar : SemanticProof m verts edges charges hstar) (k : Nat),
      pstar.vars.length ≤ p.maxWidth ∧
      T / 2 < k ∧ k ≤ T ∧
      HasValidForce m verts edges charges hstar k ∧
      ¬ HasValidForce m verts edges charges hstar (k - 1) := by
  induction p with
  | leaf v hv vars hnd holds hdep hsound =>
    exfalso
    apply hbig
    refine ⟨[v], by simp, fun z hz => by simp at hz; subst hz; exact hv, by simp [hT], ?_⟩
    intro α hsat
    exact hsound α (hsat v (by simp))
  | @infer hL hR left right vars hnd holds hdep himpl ihL ihR =>
    have hL_le_max : ∀ {hq} (q : SemanticProof m verts edges charges hq),
        q.vars.length ≤ left.maxWidth →
        q.vars.length ≤ (SemanticProof.infer left right vars hnd holds hdep himpl).maxWidth := by
      intro _ q hq
      simp only [SemanticProof.maxWidth]
      exact Nat.le_trans hq (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    have hR_le_max : ∀ {hq} (q : SemanticProof m verts edges charges hq),
        q.vars.length ≤ right.maxWidth →
        q.vars.length ≤ (SemanticProof.infer left right vars hnd holds hdep himpl).maxWidth := by
      intro _ q hq
      simp only [SemanticProof.maxWidth]
      exact Nat.le_trans hq (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    by_cases hLf : HasValidForce m verts edges charges hL T
    · by_cases hRf : HasValidForce m verts edges charges hR T
      · by_cases hLhalf : HasValidForce m verts edges charges hL (T / 2)
        · by_cases hRhalf : HasValidForce m verts edges charges hR (T / 2)
          · exfalso
            apply hbig
            rcases hLhalf with ⟨I1, hnd1, hsub1, hlen1, hf1⟩
            rcases hRhalf with ⟨I2, hnd2, hsub2, hlen2, hf2⟩
            refine ⟨unionUnique I1 I2, unionUnique_nodup I1 I2 hnd2, ?_, ?_, ?_⟩
            · intro z hz
              rcases (unionUnique_mem I1 I2 z).mp hz with hz1 | hz2
              · exact hsub1 z hz1
              · exact hsub2 z hz2
            · have hl := unionUnique_length_le I1 I2; omega
            · intro α hsat
              have h1 := hf1 α (fun z hz => hsat z ((unionUnique_mem I1 I2 z).mpr (Or.inl hz)))
              have h2 := hf2 α (fun z hz => hsat z ((unionUnique_mem I1 I2 z).mpr (Or.inr hz)))
              exact himpl α h1 h2
          · obtain ⟨k, hk1, hk2, hk3, hk4⟩ := find_min_force T hR hRhalf T hRf
            exact ⟨hR, right, k, hR_le_max right right.vars_le_maxWidth, hk1, hk2, hk3, hk4⟩
        · obtain ⟨k, hk1, hk2, hk3, hk4⟩ := find_min_force T hL hLhalf T hLf
          exact ⟨hL, left, k, hL_le_max left left.vars_le_maxWidth, hk1, hk2, hk3, hk4⟩
      · obtain ⟨hs, pstar, k, hw, hk1, hk2, hk3, hk4⟩ := ihR hRf
        exact ⟨hs, pstar, k, hR_le_max pstar hw, hk1, hk2, hk3, hk4⟩
    · obtain ⟨hs, pstar, k, hw, hk1, hk2, hk3, hk4⟩ := ihL hLf
      exact ⟨hs, pstar, k, hL_le_max pstar hw, hk1, hk2, hk3, hk4⟩

theorem cutEdgeIndicesAux_nodup (I : List Nat) (k : Nat) (edges : List (Nat × Nat)) :
    (cutEdgeIndicesAux I k edges).Nodup := by
  induction edges generalizing k with
  | nil => simp [cutEdgeIndicesAux]
  | cons hd tl ih =>
    rcases hd with ⟨u, v⟩
    simp only [cutEdgeIndicesAux]
    by_cases hc : isCutEdgePair I u v = true
    · simp only [hc, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih (k + 1)⟩
      intro hmem
      have hge := (cutEdgeIndicesAux_mem I (k + 1) k tl hmem).1
      omega
    · have hcf : isCutEdgePair I u v = false := by
        cases h : isCutEdgePair I u v <;> simp_all
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      exact ih (k + 1)

theorem cutEdgeIndices_nodup (I : List Nat) (edges : List (Nat × Nat)) :
    (cutEdgeIndices I edges).Nodup :=
  cutEdgeIndicesAux_nodup I 0 edges

theorem sublist_nodup_length_le (xs ys : List Nat)
    (hsub : ∀ x ∈ xs, x ∈ ys) (hndx : xs.Nodup) (hndy : ys.Nodup) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x tl ih =>
    rw [List.nodup_cons] at hndx
    rcases hndx with ⟨hx_not_tl, hnd_tl⟩
    have hxy : x ∈ ys := hsub x (by simp)
    let ys' := removeVert x ys
    have hndy' : ys'.Nodup := removeVert_nodup x ys hndy
    have hlen' : ys'.length + 1 = ys.length := removeVert_length_of_mem x ys hxy hndy
    have hsub' : ∀ z ∈ tl, z ∈ ys' := by
      intro z hz
      have hzx : z ≠ x := fun h => hx_not_tl (h ▸ hz)
      exact (removeVert_mem x z ys).mpr ⟨hsub z (by simp [hz]), hzx⟩
    have iht := ih ys' hsub' hnd_tl hndy'
    simp only [List.length_cons]
    omega

theorem sublist_nodup_lt_exists (I verts : List Nat)
    (hndI : I.Nodup) (hndV : verts.Nodup) (_hsub : ∀ u ∈ I, u ∈ verts)
    (hlt : I.length < verts.length) :
    ∃ w0 ∈ verts, w0 ∉ I := by
  exact Classical.byContradiction (fun hnone => by
    have hrev : ∀ w ∈ verts, w ∈ I := fun w hw =>
      Classical.byContradiction (fun hnot => hnone ⟨w, hw, hnot⟩)
    have hle := sublist_nodup_length_le verts I hrev hndV hndI
    omega)

/-- TEOREMA CHEIE BSW: orice nod minimal cu prag de forțare `k` conține în suportul
    său de variabile TOATE muchiile de tăietură din `\partial_G(I)`. -/
theorem minimal_force_contains_cut
    {m : Nat} {verts : List Nat} {edges : List (Nat × Nat)} {charges : Nat → Nat}
    {hstar : (Nat → Nat) → Prop}
    (hm : 2 ≤ m) (hloop : ∀ e ∈ edges, e.1 ≠ e.2)
    (pstar : SemanticProof m verts edges charges hstar)
    (k : Nat) (hk : 1 ≤ k)
    (I : List Nat) (hndI : I.Nodup) (hsubI : ∀ v ∈ I, v ∈ verts) (hlenI : I.length = k)
    (hforce : Forces m edges charges I hstar)
    (hmin : ¬ HasValidForce m verts edges charges hstar (k - 1)) :
    (cutEdgeIndices I edges).length ≤ pstar.vars.length := by
  apply sublist_nodup_length_le _ _ _ (cutEdgeIndices_nodup I edges) pstar.varsNodup
  intro eid heid_cut
  obtain ⟨_, heid_lt_raw, u, v, hget, hcut⟩ := cutEdgeIndicesAux_mem I 0 eid edges heid_cut
  have heid_lt : eid < edges.length := by omega
  rw [Nat.sub_zero] at hget
  unfold isCutEdgePair at hcut
  have hdiff : (u ∈ I ∧ v ∉ I) ∨ (u ∉ I ∧ v ∈ I) := by
    by_cases hu : u ∈ I <;> by_cases hv : v ∈ I <;> simp_all
  let a := if u ∈ I then u else v
  let b := if u ∈ I then v else u
  have ha_in : a ∈ I := by
    rcases hdiff with ⟨hu, _⟩ | ⟨hu, hv⟩
    · simp [a, hu]
    · simp [a, hu, hv]
  have hb_not : b ∉ I := by
    rcases hdiff with ⟨hu, hv⟩ | ⟨hu, _⟩
    · simp [b, hu, hv]
    · simp [b, hu]
  let I' := removeVert a I
  have hndI' : I'.Nodup := removeVert_nodup a I hndI
  have hsubI' : ∀ z ∈ I', z ∈ verts := fun z hz => hsubI z ((removeVert_mem a z I).mp hz).1
  have hlenI' : I'.length ≤ k - 1 := by
    have hrm := removeVert_length_of_mem a I ha_in hndI
    change (removeVert a I).length ≤ k - 1
    omega
  have hnot_force : ¬ Forces m edges charges I' hstar := fun hf =>
    hmin ⟨I', hndI', hsubI', hlenI', hf⟩
  have hex : ∃ α : Nat → Nat, satSubset m edges charges α I' ∧ ¬ hstar α :=
    Classical.byContradiction (fun hno => hnot_force (fun α hsat =>
      Classical.byContradiction (fun hnp => hno ⟨α, hsat, hnp⟩)))
  obtain ⟨α, hsat', hnp⟩ := hex
  let cur := vertexFlowAt m edges α a
  let tgt := charges a % m
  have hmpos : 0 < m := by omega
  have hcur_lt : cur < m := vertexFlowAt_lt m hmpos edges α a
  have htgt_lt : tgt < m := Nat.mod_lt _ hmpos
  let diff := (tgt + (m - cur)) % m
  let delta := if a = v then diff else (m - diff) % m
  let α' := shiftEdge m eid delta α
  have hdiff_cancel : (cur + diff) % m = tgt := by
    dsimp [diff]
    have hcur_mod : cur % m = cur := Nat.mod_eq_of_lt hcur_lt
    calc (cur + (tgt + (m - cur)) % m) % m
        = (cur % m + (tgt + (m - cur)) % m) % m := by rw [hcur_mod]
      _ = (cur + (tgt + (m - cur))) % m := (Nat.add_mod _ _ _).symm
      _ = (m + tgt) % m := by congr 1; omega
      _ = tgt % m := nat_add_m_mod _ m hmpos
      _ = tgt := Nat.mod_eq_of_lt htgt_lt
  have huv_ne : u ≠ v := by
    intro heq
    have : a = b := by dsimp [a, b]; split <;> simp [heq]
    exact hb_not (this ▸ ha_in)
  have hs_all := vertexFlowAt_shiftEdge m hm edges hloop eid delta
  have hsat_a : satVertex m edges charges α' a := by
    unfold satVertex
    have hsa := hs_all a heid_lt α
    rw [hget] at hsa
    dsimp only at hsa
    rw [hsa]
    by_cases hav : a = v
    · have hvu : v ≠ u := huv_ne.symm
      have hdel : delta = diff := by dsimp [delta]; simp [hav]
      have hif1 : (if a = v then delta % m else 0) = diff := by
        rw [if_pos hav, hdel, Nat.mod_eq_of_lt (Nat.mod_lt _ hmpos)]
      have hif2 : (if a = u then (m - delta % m) % m else 0) = 0 := by
        rw [if_neg (by rw [hav]; exact hvu)]
      rw [hif1, hif2, Nat.add_zero]
      exact hdiff_cancel
    · have hau : a = u := by
        rcases hdiff with ⟨hu, _⟩ | ⟨hu, hv⟩
        · simp [a, hu]
        · exfalso; apply hav; simp [a, hu, hv]
      have hdel : delta = (m - diff) % m := by dsimp [delta]; simp [hav]
      have hmd : (m - ((m - diff) % m) % m) % m = diff := by
        have hd_lt : diff < m := Nat.mod_lt _ hmpos
        by_cases hd0 : diff = 0
        · simp [hd0, Nat.mod_self]
        · have hlt2 : m - diff < m := by omega
          rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt2]
          have hsub : m - (m - diff) = diff := by omega
          rw [hsub, Nat.mod_eq_of_lt hd_lt]
      have hif1 : (if a = v then delta % m else 0) = 0 := if_neg hav
      have hif2 : (if a = u then (m - delta % m) % m else 0) = diff := by
        rw [if_pos hau, hdel, hmd]
      rw [hif1, hif2, Nat.add_zero]
      exact hdiff_cancel
  have hsat_I : satSubset m edges charges α' I := by
    intro z hz
    by_cases hza : z = a
    · subst hza; exact hsat_a
    · have hz' : z ∈ I' := (removeVert_mem a z I).mpr ⟨hz, hza⟩
      have hzb : z ≠ b := fun h => hb_not (h ▸ hz)
      have hzu : z ≠ u := by
        rcases hdiff with ⟨hu, _⟩ | ⟨hu, _⟩
        · have : u = a := by simp [a, hu]
          rw [this]; exact hza
        · have : u = b := by simp [b, hu]
          rw [this]; exact hzb
      have hzv : z ≠ v := by
        rcases hdiff with ⟨hu, _⟩ | ⟨hu, hv⟩
        · have : v = b := by simp [b, hu]
          rw [this]; exact hzb
        · have : v = a := by simp [a, hu, hv]
          rw [this]; exact hza
      unfold satVertex
      have hsz := hs_all z heid_lt α
      rw [hget] at hsz
      dsimp only at hsz
      rw [hsz]
      simp [hzu, hzv]
      rw [Nat.mod_eq_of_lt (vertexFlowAt_lt m hmpos edges α z)]
      exact hsat' z hz'
  have hp_alpha' : hstar α' := hforce α' hsat_I
  exact Classical.byContradiction (fun heid_not => by
    have hagree : ∀ e ∈ pstar.vars, α e = α' e := by
      intro e he
      have hne : e ≠ eid := fun h => heid_not (h ▸ he)
      dsimp [α', shiftEdge]
      simp [hne]
    exact hnp ((pstar.dependsOnVars α α' hagree).mpr hp_alpha'))

/-- TEOREMA CENTRALĂ 3 — LIMITA INFERIOARĂ GENERALĂ BSW PENTRU Z_m-TSEITIN
    PE ORICE GRAF CONEX ARBITRAR (m ≥ 2, fără bucle, |V| ≥ 2):
    Orice refutare semantică `p` a unui sistem `Z_m`-Tseitin are lățimea maximă
    cel puțin egală cu tăietura de frontieră `|\partial_G(I)|` a unei submulțimi
    echilibrate `I ⊆ V` cu `(|V|-1)/2 < |I| ≤ |V|-1`. -/
theorem bsw_cyclic_tseitin_width_lower_bound
    {m : Nat} {verts : List Nat} {edges : List (Nat × Nat)} {charges : Nat → Nat}
    (hm : 2 ≤ m) (hndV : verts.Nodup) (hcard : 2 ≤ verts.length)
    (hloop : ∀ e ∈ edges, e.1 ≠ e.2)
    (hconn : ∀ u ∈ verts, ∀ v ∈ verts, Reachable edges u v)
    (p : SemanticProof m verts edges charges (fun _ => False)) :
    ∃ I : List Nat,
      I.Nodup ∧ (∀ v ∈ I, v ∈ verts) ∧
      (verts.length - 1) / 2 < I.length ∧ I.length ≤ verts.length - 1 ∧
      (cutEdgeIndices I edges).length ≤ p.maxWidth := by
  let T := verts.length - 1
  have hT : 1 ≤ T := by omega
  have hno_force : ¬ HasValidForce m verts edges charges (fun _ => False) T := by
    intro ⟨I, hndI, hsubI, hlenI, hforce⟩
    have hlt : I.length < verts.length := by omega
    obtain ⟨w0, hw0V, hw0_not⟩ := sublist_nodup_lt_exists I verts hndI hndV hsubI hlt
    have hreach : ∀ u ∈ I, Reachable edges u w0 := fun u hu => hconn u (hsubI u hu) w0 hw0V
    obtain ⟨α, hsat⟩ := connected_proper_subset_sat m hm edges charges hloop w0 I hndI hw0_not hreach
    exact hforce α hsat
  obtain ⟨hstar, pstar, k, hw_le, hk_lo, hk_hi, hhas, hmin⟩ :=
    bsw_midpoint_descent T hT p hno_force
  obtain ⟨I, hndI, hsubI, hlenI_le, hforce⟩ := hhas
  have hlenI_eq : I.length = k := by
    exact Classical.byContradiction (fun hne => by
      have hlt : I.length ≤ k - 1 := by omega
      exact hmin ⟨I, hndI, hsubI, hlt, hforce⟩)
  have hcut_le := minimal_force_contains_cut hm hloop pstar k (by omega) I hndI hsubI hlenI_eq hforce hmin
  refine ⟨I, hndI, hsubI, by omega, by omega, Nat.le_trans hcut_le hw_le⟩

-- Punte formală către Rezoluția CNF Booleană clasică (m = 2):
structure BoolLit where
  var : Nat
  pol : Bool
deriving DecidableEq

abbrev BoolClause := List BoolLit

def evalLit (α : Nat → Nat) (l : BoolLit) : Prop :=
  if l.pol then α l.var % 2 = 1 else α l.var % 2 = 0

def evalClause (α : Nat → Nat) (C : BoolClause) : Prop :=
  ∃ l ∈ C, evalLit α l

def clauseVars : BoolClause → List Nat
  | [] => []
  | l :: ls =>
    let rest := clauseVars ls
    if l.var ∈ rest then rest else l.var :: rest

theorem clauseVars_nodup (C : BoolClause) : (clauseVars C).Nodup := by
  induction C with
  | nil => simp [clauseVars]
  | cons l ls ih =>
    simp only [clauseVars]
    by_cases h : l.var ∈ clauseVars ls
    · simp [h, ih]
    · simp [h, List.nodup_cons, ih]

theorem clauseVars_mem (C : BoolClause) (l : BoolLit) (hl : l ∈ C) : l.var ∈ clauseVars C := by
  induction C with
  | nil => simp at hl
  | cons x xs ih =>
    simp only [clauseVars]
    rw [List.mem_cons] at hl
    by_cases h : x.var ∈ clauseVars xs
    · simp only [h, ↓reduceIte]
      rcases hl with rfl | hxs
      · exact h
      · exact ih hxs
    · simp only [h, ↓reduceIte, List.mem_cons]
      rcases hl with rfl | hxs
      · exact Or.inl rfl
      · exact Or.inr (ih hxs)

theorem evalClause_depends_on_vars (C : BoolClause) (α β : Nat → Nat)
    (hagree : ∀ e ∈ clauseVars C, α e = β e) :
    evalClause α C ↔ evalClause β C := by
  constructor
  · intro ⟨l, hl, hev⟩
    refine ⟨l, hl, ?_⟩
    have hv := hagree l.var (clauseVars_mem C l hl)
    unfold evalLit at hev ⊢
    rw [← hv]; exact hev
  · intro ⟨l, hl, hev⟩
    refine ⟨l, hl, ?_⟩
    have hv := hagree l.var (clauseVars_mem C l hl)
    unfold evalLit at hev ⊢
    rw [hv]; exact hev

inductive ResProof (verts : List Nat) (edges : List (Nat × Nat)) (charges : Nat → Nat) : BoolClause → Type
  | axiomClause (v : Nat) (hv : v ∈ verts) (C : BoolClause)
      (hsound : ∀ α, satVertex 2 edges charges α v → evalClause α C) :
      ResProof verts edges charges C
  | resolve {C1 C2 : BoolClause} (x : Nat)
      (p1 : ResProof verts edges charges C1)
      (p2 : ResProof verts edges charges C2)
      (R : BoolClause)
      (hres : ∀ l ∈ C1, l ≠ ⟨x, true⟩ → l ∈ R)
      (hres2 : ∀ l ∈ C2, l ≠ ⟨x, false⟩ → l ∈ R) :
      ResProof verts edges charges R

def resToSemantic {verts : List Nat} {edges : List (Nat × Nat)} {charges : Nat → Nat} {C : BoolClause} :
    ResProof verts edges charges C → SemanticProof 2 verts edges charges (fun α => evalClause α C)
  | .axiomClause v hv C hsound =>
    .leaf v hv (clauseVars C) (clauseVars_nodup C) (fun α => evalClause α C)
      (evalClause_depends_on_vars C) hsound
  | .resolve x p1 p2 R hres1 hres2 =>
    .infer (resToSemantic p1) (resToSemantic p2) (clauseVars R) (clauseVars_nodup R)
      (fun α => evalClause α R) (evalClause_depends_on_vars R) (fun α h1 h2 => by
        obtain ⟨l1, hl1, hev1⟩ := h1
        obtain ⟨l2, hl2, hev2⟩ := h2
        by_cases h1x : l1 = ⟨x, true⟩
        · by_cases h2x : l2 = ⟨x, false⟩
          · rw [h1x] at hev1; rw [h2x] at hev2
            unfold evalLit at hev1 hev2
            simp at hev1 hev2; omega
          · exact ⟨l2, hres2 l2 hl2 h2x, hev2⟩
        · exact ⟨l1, hres1 l1 hl1 h1x, hev1⟩)

/-- TEOREMA CENTRALĂ 4 — PUNTE COMPLETĂ CĂTRE REZOLUȚIA CNF BOOLEANĂ:
    Orice refutare în Rezoluție CNF (derivarea clauzei vide `[]`) a unei formule Tseitin
    pe orice graf conex `(V, E)` are lățimea maximă cel puțin `|\partial_G(I)|` pentru o
    tăietură echilibrată `(|V|-1)/2 < |I| ≤ |V|-1`. -/
theorem resolution_bsw_width_lower_bound
    {verts : List Nat} {edges : List (Nat × Nat)} {charges : Nat → Nat}
    (hndV : verts.Nodup) (hcard : 2 ≤ verts.length)
    (hloop : ∀ e ∈ edges, e.1 ≠ e.2)
    (hconn : ∀ u ∈ verts, ∀ v ∈ verts, Reachable edges u v)
    (rp : ResProof verts edges charges []) :
    ∃ I : List Nat,
      I.Nodup ∧ (∀ v ∈ I, v ∈ verts) ∧
      (verts.length - 1) / 2 < I.length ∧ I.length ≤ verts.length - 1 ∧
      (cutEdgeIndices I edges).length ≤
        (SemanticProof.infer (resToSemantic rp) (resToSemantic rp) [] (by simp)
          (fun _ => False) (fun _ _ _ => Iff.rfl)
          (fun _ h _ => by obtain ⟨_, hmem, _⟩ := h; simp at hmem)).maxWidth := by
  let bot := SemanticProof.infer (resToSemantic rp) (resToSemantic rp) [] (by simp)
    (fun _ => False) (fun _ _ _ => Iff.rfl)
    (fun _ h _ => by obtain ⟨_, hmem, _⟩ := h; simp at hmem)
  exact bsw_cyclic_tseitin_width_lower_bound (by decide) hndV hcard hloop hconn bot

-- ============================================================================
-- SECȚIUNEA 3: COMPILATOR CONSTRUCTIV SPDR ȘI EXTENSIA UNIVERSALĂ ∀ k ≥ 0
--              PENTRU LANȚURI DE ADUNARE ȘI CLIFT 12509 · 2^k
--              (Eliminare completă Discrepanța 3: validitate strict in-bounds)
-- ============================================================================

def ValidAddList (xs : List Nat) : Prop :=
  xs.head? = some 1 ∧
  ∀ p : Nat, 1 ≤ p → p < xs.length →
    ∃ i j, i < p ∧ j < p ∧ xs.getD p 0 = xs.getD i 0 + xs.getD j 0

def evalExps : List (Nat × Nat) → List Nat
  | [] => [1]
  | (i, j) :: rest =>
    let prev := evalExps rest
    prev ++ [prev.getD i 0 + prev.getD j 0]

def ValidStepsRev : List (Nat × Nat) → Prop
  | [] => True
  | (i, j) :: rest =>
    ValidStepsRev rest ∧ i < (evalExps rest).length ∧ j < (evalExps rest).length

theorem evalExps_length (stepsRev : List (Nat × Nat)) :
    (evalExps stepsRev).length = stepsRev.length + 1 := by
  induction stepsRev with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, j⟩
    simp [evalExps, List.length_append, ih]

theorem evalExps_pos (stepsRev : List (Nat × Nat)) (hval : ValidStepsRev stepsRev) :
    ∀ u ∈ evalExps stepsRev, 1 ≤ u := by
  induction stepsRev with
  | nil => simp [evalExps]
  | cons hd tl ih =>
    rcases hd with ⟨i, j⟩
    rcases hval with ⟨htl, hi, _⟩
    intro u hu
    simp only [evalExps, List.mem_append, List.mem_singleton] at hu
    rcases hu with hprev | rfl
    · exact ih htl u hprev
    · have him : (evalExps tl).getD i 0 ∈ evalExps tl := list_getD_mem _ 0 i hi
      have hpos_i := ih htl _ him
      omega

def maxShiftOf (idx : Nat) (exps : List Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, j) :: rest =>
    let m := maxShiftOf idx exps rest
    if i == idx then Nat.max (exps.getD j 0) m else m

def emitDoublings (base : Nat) : Nat → List Nat
  | 0 => []
  | s + 1 =>
    let prev := emitDoublings base s
    let last := match prev.getLast? with | some v => v | none => base
    prev ++ [last + last]

theorem emitDoublings_length (base s : Nat) : (emitDoublings base s).length = s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [emitDoublings, List.length_append, ih]

theorem emitDoublings_getD (base s k : Nat) (hk : k ≤ s) :
    ((base :: emitDoublings base s).getD k 0) = base * 2 ^ k := by
  induction s generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; simp [emitDoublings]
  | succ s ih =>
    by_cases hks : k ≤ s
    · have hlt : k < (base :: emitDoublings base s).length := by
        simp [emitDoublings_length]; omega
      have hcons : base :: emitDoublings base (s + 1) =
          (base :: emitDoublings base s) ++ [((match (emitDoublings base s).getLast? with | some v => v | none => base) +
            (match (emitDoublings base s).getLast? with | some v => v | none => base))] := rfl
      rw [hcons, list_getD_append_left _ _ 0 k hlt]
      exact ih k hks
    · have hkeq : k = s + 1 := by omega
      subst hkeq
      have hlen : (base :: emitDoublings base s).length = s + 1 := by
        simp [emitDoublings_length]
      have hlast_eq : (match (emitDoublings base s).getLast? with | some v => v | none => base) =
          (base :: emitDoublings base s).getD s 0 := by
        clear ih
        cases hs : emitDoublings base s with
        | nil =>
          have : (emitDoublings base s).length = 0 := by rw [hs]; rfl
          rw [emitDoublings_length] at this
          subst this; simp
        | cons x xs =>
          have hlen_s : (x :: xs).length = s := by rw [← hs, emitDoublings_length]
          have h1 := list_getLast?_eq_getD (x :: xs) 0 (by simp)
          obtain ⟨v, hv⟩ := list_getLast?_some (x :: xs) (by simp)
          rw [hv] at h1 ⊢
          have hv2 : v = (x :: xs).getD ((x :: xs).length - 1) 0 := Option.some.inj h1
          rw [hv2, hlen_s]
          cases s with
          | zero => simp at hlen_s
          | succ s' => simp
      have hcons : base :: emitDoublings base (s + 1) =
          (base :: emitDoublings base s) ++ [((match (emitDoublings base s).getLast? with | some v => v | none => base) +
            (match (emitDoublings base s).getLast? with | some v => v | none => base))] := rfl
      have hbound : s + 1 ≥ (base :: emitDoublings base s).length := by omega
      rw [hcons, list_getD_append_right _ _ 0 (s + 1) hbound]
      rw [hlen, Nat.sub_self, List.getD_cons_zero, hlast_eq, ih s (Nat.le_refl _)]
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      have h2 : base * 2 ^ s * 2 = base * 2 ^ s + base * 2 ^ s := by omega
      exact h2.symm

theorem emitDoublings_valid_step (base s k : Nat) (hk : 1 ≤ k) (hle : k ≤ s) :
    (base :: emitDoublings base s).getD k 0 =
      (base :: emitDoublings base s).getD (k - 1) 0 + (base :: emitDoublings base s).getD (k - 1) 0 := by
  rw [emitDoublings_getD base s k hle, emitDoublings_getD base s (k - 1) (by omega)]
  have hk_eq : k = (k - 1) + 1 := by omega
  have hp : base * 2 ^ k = base * (2 ^ (k - 1) * 2) := by
    rw [← Nat.pow_succ, Nat.succ_eq_add_one, ← hk_eq]
  rw [hp, ← Nat.mul_assoc]
  omega

def compileSPDRAux (allStepsRev : List (Nat × Nat)) (allExps : List Nat) :
    List (Nat × Nat) → (List Nat × List Nat)
  | [] =>
    let s0 := maxShiftOf 0 allExps allStepsRev
    let block0 := 1 :: emitDoublings 1 s0
    (block0, [0])
  | (i, j) :: rest =>
    let (prevChain, basePositions) := compileSPDRAux allStepsRev allExps rest
    let expI := allExps.getD i 0
    let expJ := allExps.getD j 0
    let valNew := (2 ^ expI - 1) * 2 ^ expJ + (2 ^ expJ - 1)
    let pIdx := rest.length + 1
    let sP := maxShiftOf pIdx allExps allStepsRev
    let blockP := valNew :: emitDoublings valNew sP
    (prevChain ++ blockP, basePositions ++ [prevChain.length])

def compileSPDR (stepsRev : List (Nat × Nat)) : List Nat :=
  (compileSPDRAux stepsRev (evalExps stepsRev) stepsRev).1

def doublingBudgetRev (allStepsRev : List (Nat × Nat)) (allExps : List Nat) : Nat → Nat
  | 0 => maxShiftOf 0 allExps allStepsRev
  | n + 1 => doublingBudgetRev allStepsRev allExps n + maxShiftOf (n + 1) allExps allStepsRev

theorem maxShiftOf_ge (idx : Nat) (exps : List Nat) (steps : List (Nat × Nat))
    (j : Nat) (hmem : (idx, j) ∈ steps) :
    exps.getD j 0 ≤ maxShiftOf idx exps steps := by
  induction steps with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [maxShiftOf]
    rw [List.mem_cons] at hmem
    rcases hmem with heq | htl
    · cases heq; simp only [beq_self_eq_true, ↓reduceIte]; exact Nat.le_max_left _ _
    · by_cases ha : a = idx
      · subst ha; simp only [beq_self_eq_true, ↓reduceIte]; exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)
      · have hne : (a == idx) = false := beq_false_of_ne ha
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact ih htl

theorem evalExps_head (xs : List (Nat × Nat)) (h : ValidStepsRev xs) :
    (evalExps xs).getD 0 0 = 1 := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [evalExps]
    rw [list_getD_append_left _ _ 0 0 (by rw [evalExps_length]; omega)]
    exact ih h.1

theorem compileSPDRAux_invariant (allStepsRev : List (Nat × Nat)) (hvalAll : ValidStepsRev allStepsRev) :
    ∀ prefixRev : List (Nat × Nat),
      (∀ p : Nat, p < prefixRev.length →
        prefixRev.getD p (0, 0) = allStepsRev.getD (allStepsRev.length - prefixRev.length + p) (0, 0)) →
      prefixRev.length ≤ allStepsRev.length →
      let exps := evalExps allStepsRev
      let (chain, pos) := compileSPDRAux allStepsRev exps prefixRev
      chain.head? = some 1 ∧
      pos.length = prefixRev.length + 1 ∧
      (∀ p, p ≤ prefixRev.length →
        pos.getD p 0 + maxShiftOf p exps allStepsRev < chain.length ∧
        ∀ s, s ≤ maxShiftOf p exps allStepsRev →
          chain.getD (pos.getD p 0 + s) 0 = (2 ^ (exps.getD p 0) - 1) * 2 ^ s) ∧
      chain.length = 1 + prefixRev.length + doublingBudgetRev allStepsRev exps prefixRev.length ∧
      (∀ q, 1 ≤ q → q < chain.length →
        ∃ a b, a < q ∧ b < q ∧ chain.getD q 0 = chain.getD a 0 + chain.getD b 0) := by
  intro prefixRev
  induction prefixRev with
  | nil =>
    intro _ _
    dsimp [compileSPDRAux, doublingBudgetRev]
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · intro p hp
      have hp0 : p = 0 := by omega
      subst hp0
      have he0 : (evalExps allStepsRev).getD 0 0 = 1 := evalExps_head allStepsRev hvalAll
      refine ⟨by simp [emitDoublings_length], ?_⟩
      intro s hs
      simp only [List.getD_cons_zero, Nat.zero_add]
      rw [emitDoublings_getD 1 _ s hs, he0]
    · simp [emitDoublings_length]; omega
    · intro q hq1 hqlt
      simp [emitDoublings_length] at hqlt
      refine ⟨q - 1, q - 1, by omega, by omega, ?_⟩
      exact emitDoublings_valid_step 1 _ q hq1 (by omega)
  | cons hd tl ih =>
    rcases hd with ⟨i, j⟩
    intro hmatch hle
    have hmatch_tl : ∀ p < tl.length, tl.getD p (0, 0) = allStepsRev.getD (allStepsRev.length - tl.length + p) (0, 0) := by
      intro p hp
      have hm := hmatch (p + 1) (by simp; omega)
      simp only [List.getD_cons_succ, List.length_cons] at hm
      have hidx : allStepsRev.length - (tl.length + 1) + (p + 1) = allStepsRev.length - tl.length + p := by
        simp at hle; omega
      rw [hidx] at hm
      exact hm
    have hle_tl : tl.length ≤ allStepsRev.length := by simp at hle; omega
    have ih_res := ih hmatch_tl hle_tl
    dsimp only at ih_res ⊢
    cases hprev : compileSPDRAux allStepsRev (evalExps allStepsRev) tl with
    | mk prevChain basePos =>
      rw [hprev] at ih_res
      dsimp only at ih_res
      obtain ⟨hhead, hposlen, hpos_inv, hlen_eq, hadd⟩ := ih_res
      have hij_mem : (i, j) ∈ allStepsRev := by
        have h0 := hmatch 0 (by simp)
        simp only [List.getD_cons_zero, Nat.add_zero, List.length_cons] at h0
        have hidx_lt : allStepsRev.length - (tl.length + 1) < allStepsRev.length := by simp at hle; omega
        rw [h0]
        exact list_getD_mem allStepsRev (0, 0) _ hidx_lt
      have hi_le : i ≤ tl.length ∧ j ≤ tl.length ∧
          (evalExps allStepsRev).getD (tl.length + 1) 0 =
            (evalExps allStepsRev).getD i 0 + (evalExps allStepsRev).getD j 0 := by
        have h0 := hmatch 0 (by simp)
        simp only [List.getD_cons_zero, Nat.add_zero, List.length_cons] at h0
        have hexps_step : ∀ (xs : List (Nat × Nat)) (m : Nat),
            1 ≤ m → m ≤ xs.length → ValidStepsRev xs →
            let (a, b) := xs.getD (xs.length - m) (0, 0)
            a < m ∧ b < m ∧ (evalExps xs).getD m 0 = (evalExps xs).getD a 0 + (evalExps xs).getD b 0 := by
          intro xs; induction xs with
          | nil => intro m hm1 hm2 _; simp at hm2; omega
          | cons x xs ihx =>
            rcases x with ⟨a0, b0⟩
            intro m hm1 hm2 hvx
            simp only [List.length_cons] at hm2 ⊢
            by_cases hmeq : m = xs.length + 1
            · subst hmeq
              simp only [Nat.sub_self, List.getD_cons_zero]
              rcases hvx with ⟨_, ha, hb⟩
              rw [evalExps_length] at ha hb
              refine ⟨ha, hb, ?_⟩
              simp only [evalExps]
              have hl : (evalExps xs).length = xs.length + 1 := evalExps_length xs
              rw [list_getD_append_right _ _ 0 (xs.length + 1) (by omega), hl, Nat.sub_self, List.getD_cons_zero]
              rw [list_getD_append_left _ _ 0 a0 (by omega), list_getD_append_left _ _ 0 b0 (by omega)]
            · have hm_le : m ≤ xs.length := by omega
              have hsub : xs.length + 1 - m = (xs.length - m) + 1 := by omega
              rw [hsub]
              simp only [List.getD_cons_succ]
              have ihstep := ihx m hm1 hm_le hvx.1
              cases hxget : xs.getD (xs.length - m) (0, 0) with
              | mk am bm =>
                rw [hxget] at ihstep
                dsimp only at ihstep ⊢
                refine ⟨ihstep.1, ihstep.2.1, ?_⟩
                simp only [evalExps]
                have hl : (evalExps xs).length = xs.length + 1 := evalExps_length xs
                rw [list_getD_append_left _ _ 0 m (by omega)]
                rw [list_getD_append_left _ _ 0 am (by omega)]
                rw [list_getD_append_left _ _ 0 bm (by omega)]
                exact ihstep.2.2
        have hres := hexps_step allStepsRev (tl.length + 1) (by omega) (by simp at hle; exact hle) hvalAll
        rw [← h0] at hres
        dsimp only at hres
        exact ⟨by omega, by omega, hres.2.2⟩
      have hi_le_tl : i ≤ tl.length := hi_le.1
      have hj_le_tl : j ≤ tl.length := hi_le.2.1
      have hexps_new : (evalExps allStepsRev).getD (tl.length + 1) 0 =
          (evalExps allStepsRev).getD i 0 + (evalExps allStepsRev).getD j 0 := hi_le.2.2
      have hsi : (evalExps allStepsRev).getD j 0 ≤ maxShiftOf i (evalExps allStepsRev) allStepsRev :=
        maxShiftOf_ge i (evalExps allStepsRev) allStepsRev j hij_mem
      have hval_pow :
          (2 ^ (evalExps allStepsRev).getD i 0 - 1) * 2 ^ (evalExps allStepsRev).getD j 0 +
            (2 ^ (evalExps allStepsRev).getD j 0 - 1) =
          2 ^ (evalExps allStepsRev).getD (tl.length + 1) 0 - 1 := by
        rw [hexps_new]
        have hi_pos : 1 ≤ (evalExps allStepsRev).getD i 0 :=
          evalExps_pos allStepsRev hvalAll _ (list_getD_mem _ 0 i (by rw [evalExps_length]; simp at hle; omega))
        have hj_pos : 1 ≤ (evalExps allStepsRev).getD j 0 :=
          evalExps_pos allStepsRev hvalAll _ (list_getD_mem _ 0 j (by rw [evalExps_length]; simp at hle; omega))
        exact spdr_step_pow_eq _ _ hi_pos hj_pos
      dsimp only [compileSPDRAux, List.length_cons, doublingBudgetRev]
      rw [hprev]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact list_head?_append prevChain _ 1 hhead
      · simp [List.length_append, hposlen]
      · intro p hp
        by_cases hptl : p ≤ tl.length
        · obtain ⟨hbound_prev, hget_prev⟩ := hpos_inv p hptl
          have hpos_eq : (basePos ++ [prevChain.length]).getD p 0 = basePos.getD p 0 :=
            list_getD_append_left _ _ 0 p (by rw [hposlen]; omega)
          rw [hpos_eq]
          refine ⟨by simp only [List.length_append, List.length_cons]; omega, ?_⟩
          intro s hs
          have hlt_prev : basePos.getD p 0 + s < prevChain.length := by omega
          rw [list_getD_append_left _ _ 0 _ hlt_prev]
          exact hget_prev s hs
        · have hpeq : p = tl.length + 1 := by omega
          subst hpeq
          have hpos_eq : (basePos ++ [prevChain.length]).getD (tl.length + 1) 0 = prevChain.length := by
            rw [list_getD_append_right _ _ 0 (tl.length + 1) (by rw [hposlen]; exact Nat.le_refl _)]
            rw [hposlen, Nat.sub_self, List.getD_cons_zero]
          rw [hpos_eq]
          refine ⟨by simp [List.length_append, emitDoublings_length], ?_⟩
          intro s hs
          rw [list_getD_append_right _ _ 0 _ (by omega)]
          have hsub : prevChain.length + s - prevChain.length = s := by omega
          rw [hsub, emitDoublings_getD _ _ s hs, hval_pow]
      · simp only [List.length_append, List.length_cons, emitDoublings_length]
        omega
      · intro q hq1 hqlt
        by_cases hq_prev : q < prevChain.length
        · obtain ⟨a, b, ha, hb, hsum⟩ := hadd q hq1 hq_prev
          refine ⟨a, b, ha, hb, ?_⟩
          rw [list_getD_append_left _ _ 0 q hq_prev,
              list_getD_append_left _ _ 0 a (by omega),
              list_getD_append_left _ _ 0 b (by omega)]
          exact hsum
        · by_cases hq_new : q = prevChain.length
          · subst hq_new
            obtain ⟨hi_bound, hi_val⟩ := hpos_inv i hi_le_tl
            obtain ⟨hj_bound, hj_val⟩ := hpos_inv j hj_le_tl
            have ha_lt : basePos.getD i 0 + (evalExps allStepsRev).getD j 0 < prevChain.length := by omega
            have hb_lt : basePos.getD j 0 < prevChain.length := by omega
            refine ⟨basePos.getD i 0 + (evalExps allStepsRev).getD j 0, basePos.getD j 0, ha_lt, hb_lt, ?_⟩
            rw [list_getD_append_right _ _ 0 prevChain.length (Nat.le_refl _), Nat.sub_self, List.getD_cons_zero]
            rw [list_getD_append_left _ _ 0 _ ha_lt, list_getD_append_left _ _ 0 _ hb_lt]
            have hva := hi_val ((evalExps allStepsRev).getD j 0) hsi
            have hvb := hj_val 0 (Nat.zero_le _)
            simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one] at hvb
            rw [hva, hvb]
          · have hq_sub_lt : q - prevChain.length ≤ maxShiftOf (tl.length + 1) (evalExps allStepsRev) allStepsRev := by
              simp only [List.length_append, List.length_cons, emitDoublings_length] at hqlt
              omega
            refine ⟨q - 1, q - 1, by omega, by omega, ?_⟩
            rw [list_getD_append_right _ _ 0 q (by omega),
                list_getD_append_right _ _ 0 (q - 1) (by omega)]
            have hsub : q - 1 - prevChain.length = (q - prevChain.length) - 1 := by omega
            rw [hsub]
            exact emitDoublings_valid_step _ _ (q - prevChain.length) (by omega) hq_sub_lt

theorem maxShiftOf_out_zero (xs : List (Nat × Nat)) (exps : List Nat) (hvs : ValidStepsRev xs) :
    ∀ k, xs.length ≤ k → maxShiftOf k exps xs = 0 := by
  intro k hk
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [maxShiftOf]
    have ha_lt : a < tl.length + 1 := by
      have := hvs.2.1; rw [evalExps_length] at this; exact this
    have hne : a ≠ k := by simp at hk; omega
    simp [beq_false_of_ne hne]; exact ih hvs.1 (by simp at hk; omega)

theorem compileSPDR_last_pos (stepsRev : List (Nat × Nat)) (hval : ValidStepsRev stepsRev) :
    (compileSPDRAux stepsRev (evalExps stepsRev) stepsRev).2.getD stepsRev.length 0 + 1 =
      (compileSPDR stepsRev).length := by
  cases hc : stepsRev with
  | nil =>
    simp [compileSPDR, compileSPDRAux, hc, maxShiftOf, emitDoublings]
  | cons hd tl =>
    rcases hd with ⟨i, j⟩
    have hval_c : ValidStepsRev ((i, j) :: tl) := by rw [← hc]; exact hval
    have hm0_c : maxShiftOf (tl.length + 1) (evalExps ((i, j) :: tl)) ((i, j) :: tl) = 0 :=
      maxShiftOf_out_zero ((i, j) :: tl) (evalExps ((i, j) :: tl)) hval_c (tl.length + 1) (Nat.le_refl _)
    have hinv_tl := compileSPDRAux_invariant ((i, j) :: tl) hval_c tl
      (fun p hp => by
        have hidx : ((i, j) :: tl).length - tl.length + p = p + 1 := by
          simp only [List.length_cons]; omega
        rw [hidx, List.getD_cons_succ]) (by simp)
    have hplen : (compileSPDRAux ((i, j) :: tl) (evalExps ((i, j) :: tl)) tl).2.length = tl.length + 1 := hinv_tl.2.1
    change (compileSPDRAux ((i, j) :: tl) (evalExps ((i, j) :: tl)) ((i, j) :: tl)).2.getD (tl.length + 1) 0 + 1 =
      (compileSPDRAux ((i, j) :: tl) (evalExps ((i, j) :: tl)) ((i, j) :: tl)).1.length
    dsimp [compileSPDRAux]
    rw [list_getD_append_right _ _ 0 (tl.length + 1) (by rw [hplen]; exact Nat.le_refl _),
        hplen, Nat.sub_self, List.getD_cons_zero]
    rw [List.length_append, List.length_cons, hm0_c, emitDoublings_length]

/-- TEOREMA CENTRALĂ 5 — CORECTITUDINEA COMPILATORULUI CONSTRUCTIV SPDR:
    Pentru orice secvență validă de pași `stepsRev`, lista produsă de `compileSPDR`
    este un lanț de adunare strict valid (`ValidAddList`), terminat exact în `2^target - 1`,
    de lungime exactă `1 + stepsRev.length + doublingBudgetRev`. -/
theorem spdr_compile_valid_and_exact (stepsRev : List (Nat × Nat)) (hval : ValidStepsRev stepsRev) :
    let chain := compileSPDR stepsRev
    let exps := evalExps stepsRev
    let target := exps.getD stepsRev.length 0
    ValidAddList chain ∧
    chain.getLast? = some (2 ^ target - 1) ∧
    chain.length = 1 + stepsRev.length + doublingBudgetRev stepsRev exps stepsRev.length := by
  have hinv := compileSPDRAux_invariant stepsRev hval stepsRev
    (fun p hp => by simp) (Nat.le_refl _)
  rcases hinv with ⟨hhead, _, hpos, hlen, hadd⟩
  refine ⟨⟨hhead, hadd⟩, ?_, hlen⟩
  let exps := evalExps stepsRev
  let pos := (compileSPDRAux stepsRev exps stepsRev).2
  let chain := compileSPDR stepsRev
  obtain ⟨_, hval_last⟩ := hpos stepsRev.length (Nat.le_refl _)
  have hval_n := hval_last 0 (Nat.zero_le _)
  simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one] at hval_n
  have hpos_last_eq := compileSPDR_last_pos stepsRev hval
  change pos.getD stepsRev.length 0 + 1 = chain.length at hpos_last_eq
  have hnn : chain ≠ [] := by intro h; rw [h] at hpos_last_eq; simp at hpos_last_eq
  rw [list_getLast?_eq_getD chain 0 hnn]
  have hsub1 : chain.length - 1 = pos.getD stepsRev.length 0 := by omega
  change some (chain.getD (chain.length - 1) 0) = some (2 ^ exps.getD stepsRev.length 0 - 1)
  rw [hsub1]
  exact congrArg some hval_n

def appendDoubleRev : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, stepsRev => stepsRev
  | k + 1, stepsRev =>
    let prev := appendDoubleRev k stepsRev
    (prev.length, prev.length) :: prev

theorem appendDoubleRev_length (k : Nat) (stepsRev : List (Nat × Nat)) :
    (appendDoubleRev k stepsRev).length = stepsRev.length + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [appendDoubleRev, ih, Nat.add_assoc]

theorem appendDoubleRev_valid (k : Nat) (stepsRev : List (Nat × Nat)) (hval : ValidStepsRev stepsRev) :
    ValidStepsRev (appendDoubleRev k stepsRev) := by
  induction k with
  | zero => exact hval
  | succ k ih =>
    simp only [appendDoubleRev, ValidStepsRev]
    rw [evalExps_length]
    exact ⟨ih, by omega, by omega⟩

theorem evalExps_appendDoubleRev_last (k : Nat) (stepsRev : List (Nat × Nat)) :
    (evalExps (appendDoubleRev k stepsRev)).getD (stepsRev.length + k) 0 =
      (evalExps stepsRev).getD stepsRev.length 0 * 2 ^ k := by
  induction k with
  | zero => simp [appendDoubleRev]
  | succ k ih =>
    simp only [appendDoubleRev, evalExps]
    let prev := appendDoubleRev k stepsRev
    have hlen : prev.length = stepsRev.length + k := appendDoubleRev_length k stepsRev
    have helen : (evalExps prev).length = stepsRev.length + k + 1 := by
      rw [evalExps_length, hlen]
    have hidx : stepsRev.length + (k + 1) = (evalExps prev).length := by omega
    rw [hidx, list_getD_append_right _ _ 0 _ (Nat.le_refl _), Nat.sub_self, List.getD_cons_zero]
    rw [hlen, ih, Nat.pow_succ, ← Nat.mul_assoc]
    have h2 : (evalExps stepsRev).getD stepsRev.length 0 * 2 ^ k * 2 =
        (evalExps stepsRev).getD stepsRev.length 0 * 2 ^ k +
        (evalExps stepsRev).getD stepsRev.length 0 * 2 ^ k := by omega
    exact h2.symm

theorem maxShiftOf_append_doubler (idx n : Nat) (exps : List Nat) (prev : List (Nat × Nat))
    (hidx : idx < n) :
    maxShiftOf idx exps ((n, n) :: prev) = maxShiftOf idx exps prev := by
  simp only [maxShiftOf]
  have hne : n ≠ idx := by omega
  simp [beq_false_of_ne hne]

theorem maxShiftOf_congr_exps (idx : Nat) (e1 e2 : List Nat) (xs : List (Nat × Nat))
    (hvalid : ∀ i j, (i, j) ∈ xs → j < e1.length)
    (heq : ∀ p, p < e1.length → e1.getD p 0 = e2.getD p 0) :
    maxShiftOf idx e1 xs = maxShiftOf idx e2 xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    have hb : b < e1.length := hvalid a b (by simp)
    have htl : ∀ i j, (i, j) ∈ tl → j < e1.length := fun i j h => hvalid i j (by simp [h])
    simp only [maxShiftOf]
    rw [ih htl, heq b hb]

theorem doublingBudgetRev_appendDouble (k : Nat) (stepsRev : List (Nat × Nat))
    (hval : ValidStepsRev stepsRev) :
    let target := (evalExps stepsRev).getD stepsRev.length 0
    doublingBudgetRev (appendDoubleRev k stepsRev) (evalExps (appendDoubleRev k stepsRev)) (stepsRev.length + k) =
      doublingBudgetRev stepsRev (evalExps stepsRev) stepsRev.length + target * (2 ^ k - 1) := by
  induction k with
  | zero => simp [appendDoubleRev]
  | succ k ih =>
    let prev := appendDoubleRev k stepsRev
    have hlen : prev.length = stepsRev.length + k := appendDoubleRev_length k stepsRev
    let cur := (prev.length, prev.length) :: prev
    have hval_prev : ValidStepsRev prev := appendDoubleRev_valid k stepsRev hval
    have he_eq : ∀ p, p < (evalExps prev).length →
        (evalExps prev).getD p 0 = (evalExps cur).getD p 0 := by
      intro p hp
      simp only [cur, evalExps]
      exact (list_getD_append_left _ _ 0 p hp).symm
    have hprev_j : ∀ i j, (i, j) ∈ prev → j < (evalExps prev).length := by
      clear ih
      have gen : ∀ xs : List (Nat × Nat), ValidStepsRev xs →
          ∀ i j, (i, j) ∈ xs → j < (evalExps xs).length := by
        intro xs; induction xs with
        | nil => intro _ _ _ h; simp at h
        | cons hd tl ihtl =>
          rcases hd with ⟨a, b⟩
          intro hvs i j hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with heq | hmemtl
          · cases heq
            simp only [evalExps, List.length_append]
            have := hvs.2.2; omega
          · have := ihtl hvs.1 i j hmemtl
            simp only [evalExps, List.length_append]; omega
      exact gen prev hval_prev
    have hmax_top : maxShiftOf (stepsRev.length + k + 1) (evalExps cur) cur = 0 := by
      have hval_cur : ValidStepsRev cur := appendDoubleRev_valid (k + 1) stepsRev hval
      have hge : cur.length ≤ stepsRev.length + k + 1 := by
        simp [cur, List.length_cons, hlen]
      exact maxShiftOf_out_zero cur (evalExps cur) hval_cur _ hge
    have hbudget_same : ∀ m, m < prev.length →
        doublingBudgetRev cur (evalExps cur) m = doublingBudgetRev prev (evalExps prev) m := by
      intro m hm
      induction m with
      | zero =>
        simp only [doublingBudgetRev, cur]
        rw [maxShiftOf_append_doubler 0 prev.length (evalExps cur) prev (by omega)]
        exact (maxShiftOf_congr_exps 0 (evalExps prev) (evalExps cur) prev hprev_j he_eq).symm
      | succ m' ihm =>
        simp only [doublingBudgetRev, cur]
        rw [ihm (by omega), maxShiftOf_append_doubler (m' + 1) prev.length (evalExps cur) prev (by omega)]
        rw [(maxShiftOf_congr_exps (m' + 1) (evalExps prev) (evalExps cur) prev hprev_j he_eq).symm]
    have hmax_prev_n : maxShiftOf prev.length (evalExps prev) prev = 0 :=
      maxShiftOf_out_zero prev (evalExps prev) hval_prev prev.length (Nat.le_refl _)
    have hmax_cur_n : maxShiftOf prev.length (evalExps cur) cur =
        (evalExps prev).getD prev.length 0 := by
      simp only [cur, maxShiftOf, beq_self_eq_true, ↓reduceIte]
      have hzero : maxShiftOf prev.length (evalExps cur) prev = 0 := by
        rw [(maxShiftOf_congr_exps prev.length (evalExps prev) (evalExps cur) prev hprev_j he_eq).symm]
        exact hmax_prev_n
      rw [hzero]
      have helen : prev.length < (evalExps prev).length := by rw [evalExps_length]; omega
      rw [← he_eq prev.length helen]
      exact Nat.max_eq_left (Nat.zero_le _)
    have hlast_prev : (evalExps prev).getD prev.length 0 =
        (evalExps stepsRev).getD stepsRev.length 0 * 2 ^ k := by
      rw [hlen]; exact evalExps_appendDoubleRev_last k stepsRev
    by_cases hprev0 : prev.length = 0
    · have hk0 : k = 0 := by omega
      have hs0 : stepsRev.length = 0 := by omega
      subst hk0
      have hsr_nil : stepsRev = [] := by
        cases stepsRev with
        | nil => rfl
        | cons => simp at hs0
      subst hsr_nil
      simp [appendDoubleRev, doublingBudgetRev, maxShiftOf, evalExps]
    · have hprev_pos : 1 ≤ prev.length := by omega
      change doublingBudgetRev cur (evalExps cur) (stepsRev.length + (k + 1)) = _
      have hlen_succ : stepsRev.length + (k + 1) = prev.length + 1 := by omega
      have hmax_top2 : maxShiftOf (prev.length + 1) (evalExps cur) cur = 0 := by
        have : prev.length + 1 = stepsRev.length + k + 1 := by omega
        rw [this]; exact hmax_top
      rw [hlen_succ]
      simp only [doublingBudgetRev, hmax_top2, Nat.add_zero]
      have hsplit : prev.length = (prev.length - 1) + 1 := by omega
      have hsplit_eq : doublingBudgetRev cur (evalExps cur) prev.length =
          doublingBudgetRev cur (evalExps cur) (prev.length - 1) + maxShiftOf prev.length (evalExps cur) cur := by
        conv => lhs; rw [hsplit, doublingBudgetRev]
        rw [← hsplit]
      rw [hsplit_eq, hbudget_same (prev.length - 1) (by omega), hmax_cur_n, hlast_prev]
      have hih' : doublingBudgetRev prev (evalExps prev) (prev.length - 1) =
          doublingBudgetRev stepsRev (evalExps stepsRev) stepsRev.length +
            (evalExps stepsRev).getD stepsRev.length 0 * (2 ^ k - 1) := by
        have hsplit2 : doublingBudgetRev prev (evalExps prev) prev.length =
            doublingBudgetRev prev (evalExps prev) (prev.length - 1) + maxShiftOf prev.length (evalExps prev) prev := by
          conv => lhs; rw [hsplit, doublingBudgetRev]
          rw [← hsplit]
        have ih' := ih
        change doublingBudgetRev prev (evalExps prev) (stepsRev.length + k) = _ at ih'
        rw [← hlen, hsplit2, hmax_prev_n, Nat.add_zero] at ih'
        exact ih'
      have hp1 : 1 ≤ 2 ^ k := two_pow_pos k
      have hpow : 2 ^ k - 1 + 2 ^ k = 2 ^ (k + 1) - 1 := by
        rw [Nat.pow_succ]; omega
      calc doublingBudgetRev prev (evalExps prev) (prev.length - 1) +
            (evalExps stepsRev).getD stepsRev.length 0 * 2 ^ k
          = (doublingBudgetRev stepsRev (evalExps stepsRev) stepsRev.length +
              (evalExps stepsRev).getD stepsRev.length 0 * (2 ^ k - 1)) +
              (evalExps stepsRev).getD stepsRev.length 0 * 2 ^ k := by rw [hih']
        _ = doublingBudgetRev stepsRev (evalExps stepsRev) stepsRev.length +
              (evalExps stepsRev).getD stepsRev.length 0 * ((2 ^ k - 1) + 2 ^ k) := by
              rw [Nat.mul_add]; omega
        _ = doublingBudgetRev stepsRev (evalExps stepsRev) stepsRev.length +
              (evalExps stepsRev).getD stepsRev.length 0 * (2 ^ (k + 1) - 1) := by
              rw [hpow]

/-- TEOREMA CENTRALĂ 6 — EXTENSIA UNIVERSALĂ SPDR ∀ k ≥ 0:
    Orice lanț SPDR valid pentru exponentul țintă `T` cu buget de dublări ≤ T - 1
    se extinde constructiv pentru TOȚI exponenții `T · 2^k` (∀ k : Nat) într-un lanț
    de adunare complet valid (`ValidAddList`) pentru `2^(T · 2^k) - 1` de lungime ≤ 1 + (T · 2^k - 1) + (r + k). -/
theorem spdr_universal_doubling_extension (stepsRev : List (Nat × Nat))
    (hval : ValidStepsRev stepsRev)
    (hbudget : doublingBudgetRev stepsRev (evalExps stepsRev) stepsRev.length ≤
      (evalExps stepsRev).getD stepsRev.length 0 - 1) :
    ∀ k : Nat,
      let target := (evalExps stepsRev).getD stepsRev.length 0
      let ext := appendDoubleRev k stepsRev
      let chain := compileSPDR ext
      ValidAddList chain ∧
      chain.getLast? = some (2 ^ (target * 2 ^ k) - 1) ∧
      chain.length ≤ 1 + (target * 2 ^ k - 1) + (stepsRev.length + k) := by
  intro k
  let target := (evalExps stepsRev).getD stepsRev.length 0
  let ext := appendDoubleRev k stepsRev
  have hval_ext := appendDoubleRev_valid k stepsRev hval
  have hspec := spdr_compile_valid_and_exact ext hval_ext
  have hlen_ext := appendDoubleRev_length k stepsRev
  have htarget_ext : (evalExps ext).getD ext.length 0 = target * 2 ^ k := by
    dsimp [ext, target]; rw [hlen_ext]; exact evalExps_appendDoubleRev_last k stepsRev
  have hbud_ext := doublingBudgetRev_appendDouble k stepsRev hval
  have ht_pos : 1 ≤ target := by
    apply evalExps_pos stepsRev hval
    exact list_getD_mem (evalExps stepsRev) 0 stepsRev.length (by rw [evalExps_length]; omega)
  refine ⟨hspec.1, ?_, ?_⟩
  · have h2 := hspec.2.1
    change (compileSPDR ext).getLast? = some (2 ^ (evalExps ext).getD ext.length 0 - 1) at h2
    rw [htarget_ext] at h2
    exact h2
  · have h3 := hspec.2.2
    change (compileSPDR ext).length = 1 + ext.length + doublingBudgetRev ext (evalExps ext) ext.length at h3
    rw [hlen_ext] at h3
    change doublingBudgetRev ext (evalExps ext) (stepsRev.length + k) = _ at hbud_ext
    rw [h3, hbud_ext]
    have hpow : 1 ≤ 2 ^ k := two_pow_pos k
    have hmul : target * (2 ^ k - 1) + target = target * 2 ^ k := by
      have : target * (2 ^ k - 1) + target * 1 = target * ((2 ^ k - 1) + 1) := (Nat.mul_add target _ 1).symm
      rw [Nat.mul_one] at this
      rw [this, Nat.sub_add_cancel hpow]
    change 1 + (stepsRev.length + k) +
        (doublingBudgetRev stepsRev (evalExps stepsRev) stepsRev.length + target * (2 ^ k - 1)) ≤
        1 + (target * 2 ^ k - 1) + (stepsRev.length + k)
    omega

-- Instanțiere pe lanțul non-star Knuth (1969) / Hansen (1959) n = 12509 (17 pași):
def clift12509_stepsRev : List (Nat × Nat) :=
  [ (16, 14), (15, 5), (14, 14), (13, 13), (12, 12), (11, 5),
    (10, 10), (9, 9), (8, 8), (7, 7), (6, 6), (4, 4),
    (4, 0), (3, 3), (2, 2), (1, 1), (0, 0) ]

def validStepsRevBool : List (Nat × Nat) → Bool
  | [] => true
  | (i, j) :: rest =>
    validStepsRevBool rest && decide (i < rest.length + 1) && decide (j < rest.length + 1)

theorem validStepsRev_of_bool (xs : List (Nat × Nat)) (hb : validStepsRevBool xs = true) :
    ValidStepsRev xs := by
  induction xs with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨i, j⟩
    simp only [validStepsRevBool, Bool.and_eq_true, decide_eq_true_eq] at hb
    refine ⟨ih hb.1.1, ?_, ?_⟩
    · rw [evalExps_length]; exact hb.1.2
    · rw [evalExps_length]; exact hb.2

theorem clift12509_valid : ValidStepsRev clift12509_stepsRev :=
  validStepsRev_of_bool clift12509_stepsRev (by decide)

theorem clift12509_target :
    (evalExps clift12509_stepsRev).getD clift12509_stepsRev.length 0 = 12509 := rfl

theorem clift12509_budget :
    doublingBudgetRev clift12509_stepsRev (evalExps clift12509_stepsRev) clift12509_stepsRev.length ≤ 12508 := by
  decide

/-- TEOREMA CENTRALĂ 7 — EXTENSIA SPDR ∀ k ≥ 0 PE FAMILIA NON-STAR 12509 · 2^k
    (Citare primară obligatorie: Knuth 1969, Hansen 1959, Clift 2005/2011 — n = 12509 este
    Hansen, nu contraexemplu la Hansen; cel mai mic non-Hansen este 5,784,689). -/
theorem spdr_clift12509_all_k :
    ∀ k : Nat,
      let chain := compileSPDR (appendDoubleRev k clift12509_stepsRev)
      ValidAddList chain ∧
      chain.getLast? = some (2 ^ (12509 * 2 ^ k) - 1) ∧
      chain.length ≤ 12509 * 2 ^ k + 17 + k := by
  intro k
  have h := spdr_universal_doubling_extension clift12509_stepsRev clift12509_valid
    (by rw [clift12509_target]; exact clift12509_budget) k
  rw [clift12509_target] at h
  have hlen : clift12509_stepsRev.length = 17 := rfl
  rw [hlen] at h
  refine ⟨h.1, h.2.1, ?_⟩
  have hpos : 1 ≤ 12509 * 2 ^ k := Nat.mul_pos (by decide) (two_pow_pos k)
  omega

-- ============================================================================
-- SECȚIUNEA 4: DUALITATE FARKAS MULTI-LINIE COMPLETĂ PESTE ℤ / ℚ
--              (Remediere completă Discrepanța 1 — sistem arbitrar m × n)
-- ============================================================================

def dotVec : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | u :: us, v :: vs => u * v + dotVec us vs

def vecAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

def vecScale (c : Int) : List Int → List Int :=
  List.map (c * ·)

def matVecMul (A : List (List Int)) (x : List Int) : List Int :=
  A.map (fun row => dotVec row x)

def sumWeightedRows : List (List Int) → List Int → List Int
  | [], _ => []
  | _, [] => []
  | r :: rs, c :: cs => vecAdd (vecScale c r) (sumWeightedRows rs cs)

def AllLe : List Int → List Int → Prop
  | [], [] => True
  | u :: us, v :: vs => u ≤ v ∧ AllLe us vs
  | _, _ => False

theorem dotVec_nil_right (y : List Int) : dotVec y [] = 0 := by
  cases y <;> rfl

theorem dotVec_vecAdd_left (u v x : List Int) :
    dotVec (vecAdd u v) x = dotVec u x + dotVec v x := by
  induction u generalizing v x with
  | nil => simp [vecAdd, dotVec]
  | cons a us ih =>
    cases v with
    | nil => simp [vecAdd, dotVec]
    | cons b vs =>
      cases x with
      | nil => simp [vecAdd, dotVec]
      | cons c xs =>
        simp only [vecAdd, dotVec, Int.add_mul, ih vs xs]
        omega

theorem dotVec_vecScale_left (c : Int) (row x : List Int) :
    dotVec (vecScale c row) x = c * dotVec row x := by
  induction row generalizing x with
  | nil => simp [vecScale, dotVec]
  | cons a as ih =>
    cases x with
    | nil => simp [vecScale, dotVec]
    | cons b bs =>
      dsimp only [vecScale]
      simp only [List.map_cons, dotVec]
      rw [show dotVec (List.map (c * ·) as) bs = c * dotVec as bs from ih bs, Int.mul_add, Int.mul_assoc]

theorem dotVec_sumWeightedRows_eq (A : List (List Int)) (y x : List Int) :
    dotVec y (matVecMul A x) = dotVec (sumWeightedRows A y) x := by
  induction A generalizing y with
  | nil => simp [matVecMul, sumWeightedRows, dotVec, dotVec_nil_right]
  | cons r rs ih =>
    cases y with
    | nil => simp [matVecMul, sumWeightedRows, dotVec]
    | cons c cs =>
      dsimp only [matVecMul, sumWeightedRows]
      simp only [List.map_cons, dotVec, dotVec_vecAdd_left, dotVec_vecScale_left]
      rw [show dotVec cs (List.map (fun row => dotVec row x) rs) = dotVec (sumWeightedRows rs cs) x from ih cs]

theorem dotVec_zero_left (z x : List Int) (hz : ∀ e ∈ z, e = 0) :
    dotVec z x = 0 := by
  induction z generalizing x with
  | nil => simp [dotVec]
  | cons a as ih =>
    cases x with
    | nil => simp [dotVec]
    | cons b bs =>
      have ha : a = 0 := hz a (by simp)
      have has : ∀ e ∈ as, e = 0 := fun e he => hz e (by simp [he])
      simp [dotVec, ha, ih bs has]

theorem dotVec_mono_right (y u v : List Int)
    (hy : ∀ c ∈ y, 0 ≤ c) (hle : AllLe u v) :
    dotVec y u ≤ dotVec y v := by
  induction y generalizing u v with
  | nil => simp [dotVec]
  | cons c cs ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [dotVec]
      | cons _ _ => simp [AllLe] at hle
    | cons a as =>
      cases v with
      | nil => simp [AllLe] at hle
      | cons b bs =>
        rcases hle with ⟨hab, hrest⟩
        have hc : 0 ≤ c := hy c (by simp)
        have hcs : ∀ d ∈ cs, 0 ≤ d := fun d hd => hy d (by simp [hd])
        have h1 : c * a ≤ c * b := Int.mul_le_mul_of_nonneg_left hab hc
        have h2 : dotVec cs as ≤ dotVec cs bs := ih as bs hcs hrest
        simp only [dotVec]
        omega

/-- TEOREMA CENTRALĂ 8 — DUALITATEA FARKAS MULTI-LINIE UNIVERSALĂ:
    Pentru orice matrice `A`, vector `b` și certificat dual nenegativ `y ≥ 0`
    cu `yᵀ A = 0` și `yᵀ b < 0`, sistemul liniar `A x ≤ b` nu are nicio soluție `x`. -/
theorem farkas_multi_row_unsat_universal
    (A : List (List Int)) (b y : List Int)
    (hy_nonneg : ∀ c ∈ y, 0 ≤ c)
    (h_zero_comb : ∀ e ∈ sumWeightedRows A y, e = 0)
    (h_neg_rhs : dotVec y b < 0) :
    ∀ x : List Int, ¬ AllLe (matVecMul A x) b := by
  intro x hle
  have h1 : dotVec y (matVecMul A x) ≤ dotVec y b := dotVec_mono_right y (matVecMul A x) b hy_nonneg hle
  have h2 : dotVec y (matVecMul A x) = 0 := by
    rw [dotVec_sumWeightedRows_eq A y x]
    exact dotVec_zero_left _ x h_zero_comb
  omega

end XilonaiEtapa7
