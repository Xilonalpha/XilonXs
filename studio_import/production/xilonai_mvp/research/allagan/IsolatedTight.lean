import TightLineGeometry

namespace XILONAI.CompletionSaturation
open Finset XILONAI.Transversals
open scoped BigOperators
variable {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Fintype ι]

theorem e2_tight_two_exterior_omits_pivot
    (B : ι → Finset α) (A D R : Finset α)
    (i : ι) (a d : α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hR : R.card = Fintype.card ι) (hs : 6 ≤ Fintype.card ι)
    (eA : exteriorPalette B A = {a}) (eD : exteriorPalette B D = {d})
    (haR : a ∈ R) (hdR : d ∈ R)
    (hQ : ∀ j, j ≠ i → (neutralBlocks B A D j).card ≤ Fintype.card ι-2)
    (tight : dualLoad (targetUniverse B A D) (fun R T => R ⊆ T)
      (e2Weight B A D (Fintype.card ι : ℝ) ((Fintype.card ι-2 : ℕ):ℝ)) R = 1) :
    ∃ k, k ≠ i ∧ Disjoint R (B i) ∧ Disjoint R (B k) := by
  classical
  obtain ⟨haA,hao⟩ := (mem_exteriorPalette B A a).mp (by simp [eA])
  obtain ⟨hdD,hdo⟩ := (mem_exteriorPalette B D d).mp (by simp [eD])
  have had : a ≠ d := fun h => disjoint_left.mp hAD haA (h.symm ▸ hdD)
  have f0 : extensions (bothChoices B A D) R = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨h,inc⟩ := (mem_extensions _ R T).mp ht
    exact forced_no_outside B A D T bd h (inc haR) hao
  have b0 (j : ι) : extensions (doubledAt B A D j) R = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨h,inc⟩ := (mem_extensions _ R T).mp ht
    have hh : T ∈ allDoubled B A D := mem_biUnion.mpr ⟨j,mem_univ j,h⟩
    exact double_no_outside B A D T ((mem_allDoubled_iff B A D T bd hAD).mp hh).2 (inc haR) hao
  have one0 (X Y : Finset α) (x z : α) (hXY : Disjoint X Y)
      (exX : exteriorPalette B X = {x}) (hn : z ≠ x) (hz : z ∈ R) (hzo : Outside B z) :
      extensions (oneATargets B X Y) R = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨h,inc⟩ := (mem_extensions _ R T).mp ht
    obtain ⟨_,u,_,hu,hout,unique⟩ := (mem_oneATargets_iff B X Y T bd hXY).mp h
    have hu' := (mem_exteriorPalette B X u).mpr ⟨hu,hout⟩
    rw [exX,mem_singleton] at hu'
    exact hn ((unique z (inc hz) hzo).trans hu')
  unfold dualLoad at tight
  rw [sum_e2_incidence,f0,one0 A D a d hAD eA had.symm hdR hdo,
    one0 D A d a hAD.symm eD had haR hao] at tight
  simp only [b0,card_empty,Nat.cast_zero,zero_mul,sum_const_zero,add_zero,zero_add] at tight
  let n := Fintype.card ι
  let q := n-2
  have hn : 0 < n := by omega
  have hq : 0 < q := by omega
  have nz : (n:ℝ)*(q:ℝ) ≠ 0 := by positivity
  change ((extensions (twoExternal B A D) R).card:ℝ) *
    (1/((n:ℝ)*(q:ℝ))) = 1 at tight
  have hmass : ((extensions (twoExternal B A D) R).card:ℝ) = (n:ℝ)*(q:ℝ) := by
    field_simp [nz] at tight
    linarith
  have quota : n*q ≤ (extensions (twoExternal B A D) R).card := by exact_mod_cast hmass.ge
  exact e2_two_exterior_omits_pivot B A D R i a d bd hAD hR hs eA eD haR hdR hQ quota

#print axioms e2_tight_two_exterior_omits_pivot
end XILONAI.CompletionSaturation
