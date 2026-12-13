import E2Dual
import PendentCapacity

namespace XILONAI.CompletionSaturation
open Finset
open scoped BigOperators

variable {T R : Type*} [DecidableEq T] [DecidableEq R]

def multiplicity (C : Finset R) (hits : R → T → Prop) [DecidableRel hits] (t : T) : ℕ :=
  (C.filter (fun r => hits r t)).card

def dualLoad (F : Finset T) (hits : R → T → Prop) [DecidableRel hits] (w : T → ℝ) (r : R) : ℝ :=
  ∑ t ∈ F, if hits r t then w t else 0

theorem dual_load_sum (C : Finset R) (F : Finset T) (hits : R → T → Prop)
    [DecidableRel hits] (w : T → ℝ) :
    (∑ r ∈ C, dualLoad F hits w r) =
    ∑ t ∈ F, (multiplicity C hits t : ℝ) * w t := by
  unfold dualLoad multiplicity
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_filter]
  simp

/-- Equality in finite weighted covering duality forces both
complementarity conditions. Coverage of zero-weight targets is
still an independent primal condition. -/
theorem dual_saturation (C : Finset R) (F : Finset T) (hits : R → T → Prop)
    [DecidableRel hits] (w : T → ℝ)
    (wn : ∀ t ∈ F, 0 ≤ w t)
    (cover : ∀ t ∈ F, 1 ≤ multiplicity C hits t)
    (cap : ∀ r ∈ C, dualLoad F hits w r ≤ 1)
    (optimal : (C.card : ℝ) = ∑ t ∈ F, w t) :
    (∀ r ∈ C, dualLoad F hits w r = 1) ∧
    (∀ t ∈ F, 0 < w t → multiplicity C hits t = 1) := by
  let slack (r : R) : ℝ := 1 - dualLoad F hits w r
  let extra (t : T) : ℝ := ((multiplicity C hits t : ℝ)-1) * w t
  have hs : ∀ r ∈ C, 0 ≤ slack r := fun r hr => sub_nonneg.mpr (cap r hr)
  have he : ∀ t ∈ F, 0 ≤ extra t := fun t ht =>
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast cover t ht)) (wn t ht)
  have H := dual_load_sum C F hits w
  have x : (∑ r ∈ C, slack r) = (C.card : ℝ) - ∑ r ∈ C, dualLoad F hits w r := by
    simp [slack, Finset.sum_sub_distrib]
  have y : (∑ t ∈ F, extra t) = (∑ t ∈ F, (multiplicity C hits t : ℝ)*w t) - ∑ t ∈ F, w t := by
    simp [extra, sub_mul, Finset.sum_sub_distrib]
  have hx : ∑ r ∈ C, slack r = 0 := by
    have := Finset.sum_nonneg he
    have := Finset.sum_nonneg hs
    linarith
  have hy : ∑ t ∈ F, extra t = 0 := by linarith
  refine ⟨?_,?_⟩
  · intro r hr
    have l := Finset.single_le_sum (f:=slack) hs hr
    rw [hx] at l
    have H0 := hs r hr
    dsimp [slack] at l H0
    linarith
  · intro t ht pos
    have l := Finset.single_le_sum (f:=extra) he ht
    rw [hy] at l
    have h0 := he t ht
    have z : extra t = 0 := le_antisymm l h0
    have k : (multiplicity C hits t : ℝ) - 1 = 0 :=
      (mul_eq_zero.mp z).resolve_right (ne_of_gt pos)
    exact_mod_cast (sub_eq_zero.mp k)

theorem exactCover_saturates_minimalTargets {α : Type*} [DecidableEq α]
    (C F : Finset (Finset α)) (w : Finset α → ℝ)
    (wn : ∀ t ∈ F, 0 ≤ w t)
    (cover : ∀ t ∈ F, ∃ r ∈ C, r ⊆ t)
    (cap : ∀ r ∈ C, dualLoad F (fun a b : Finset α => a ⊆ b) w r ≤ 1)
    (opt : (C.card : ℝ) = ∑ t ∈ F,w t) :
    (∀ r ∈ C, dualLoad F (fun a b : Finset α => a ⊆ b) w r = 1) ∧
    (∀ t ∈ F, 0 < w t → ∃! r, r ∈ C ∧ r ⊆ t) := by
  have cov : ∀ t ∈ F, 1 ≤ multiplicity C (fun a b : Finset α => a ⊆ b) t := by
    intro t ht
    obtain ⟨r,hr,hst⟩ := cover t ht
    have H : (C.filter fun a => a ⊆ t).Nonempty := ⟨r,mem_filter.mpr ⟨hr,hst⟩⟩
    exact H.card_pos
  obtain ⟨hc,hm⟩ := dual_saturation C F _ w wn cov cap opt
  refine ⟨hc,?_⟩
  intro t ht hp
  have h := hm t ht hp
  change (C.filter (fun a => a ⊆ t)).card=1 at h
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h
  exact ⟨x,mem_filter.mp (by rw [hx]; exact mem_singleton_self _),fun y hy =>
    mem_singleton.mp (hx ▸ mem_filter.mpr hy)⟩

#print axioms dual_saturation
#print axioms exactCover_saturates_minimalTargets
end XILONAI.CompletionSaturation
