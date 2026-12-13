import ProfileSaturation
namespace XILONAI.Transversals
open Finset
open scoped BigOperators
variable {ι α : Type*} [DecidableEq α] [Fintype ι]
theorem pendent_tight_exterior_split [DecidableEq ι]
    (B : ι → Finset α) (A D R : Finset α) (i : ι) (a d0 : α) (p q : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (hR : R.card = Fintype.card ι) (ha : a ∈ R) (hp : 0 < p) (hq : 0 < q)
    (hpivot : ∀ z ∈ B i, z ∈ D → z=d0)
    (hP : ∀ j, (withoutColor B d0 j \ A).card ≤ p)
    (hQ : ∀ j, j ≠ i → (neutralBlocks B A D j).card ≤ q)
    (tight : XILONAI.CompletionSaturation.dualLoad
      (targetUniverse B A D) (fun R T => R ⊆ T)
      (pendentWeight B A D i a d0 (p:ℝ) (q:ℝ)) R = 1) :
    let N := extensions (pendentNormal B A D d0) R
    let S := extensions (pendentSpecial B A D i a d0) R
    (N.card=p ∧ S=∅) ∨ (N=∅ ∧ S.card=q) := by
  classical
  dsimp only
  let N := extensions (pendentNormal B A D d0) R
  let S := extensions (pendentSpecial B A D i a d0) R
  have subN : N ⊆ targetUniverse B A D := by
    intro T ht
    have h := ((mem_pendentNormal B A D T d0).mp ((mem_extensions _ R T).mp ht).1).1
    simp [targetUniverse,h]
  have subS : S ⊆ targetUniverse B A D := by
    intro T ht
    have h := ((mem_pendentSpecial_iff B A D T i a d0 bd hAD hdi hdD hao haA).mp
      ((mem_extensions _ R T).mp ht).1).1
    simp [targetUniverse,h]
  have he : (∑ T ∈ targetUniverse B A D, if R ⊆ T then
      pendentWeight B A D i a d0 (p:ℝ) (q:ℝ) T else 0) =
      (N.card:ℝ)*(1/(p:ℝ))+(S.card:ℝ)*(1/(q:ℝ)) := by
    rw [← sum_classWeight _ _ subN,← sum_classWeight _ _ subS, ← sum_add_distrib]
    apply sum_congr rfl
    intro T _
    by_cases h : R ⊆ T
    · rw [if_pos h,pendentWeight,ordinary_part_zero_outside B A D T bd hAD p (h ha) hao]
      simp [pendentExteriorWeight,classWeight,N,S,h]
    · simp [classWeight,N,S,h]
  unfold XILONAI.CompletionSaturation.dualLoad at tight
  rw [he] at tight
  have hex := normal_special_exclusive B A D R i a d0 bd hAD hdi hdD hao haA hR hpivot
  by_cases hn : N.Nonempty
  · have hs : S=∅ := not_nonempty_iff_eq_empty.mp (fun h => hex ⟨hn,h⟩)
    rw [hs] at tight
    simp only [card_empty,Nat.cast_zero,zero_mul,add_zero] at tight
    have hp' : (p:ℝ) ≠ 0 := by positivity
    have hcard : (N.card:ℝ) = (p:ℝ) := by
      field_simp [hp'] at tight
      linarith
    exact .inl ⟨by exact_mod_cast hcard,hs⟩
  · have hn' := not_nonempty_iff_eq_empty.mp hn
    rw [hn'] at tight
    simp only [card_empty,Nat.cast_zero,zero_mul,zero_add] at tight
    have hq' : (q:ℝ) ≠ 0 := by positivity
    have hcard : (S.card:ℝ) = (q:ℝ) := by
      field_simp [hq'] at tight
      linarith
    exact .inr ⟨hn',by exact_mod_cast hcard⟩

#print axioms pendent_tight_exterior_split
end XILONAI.Transversals
