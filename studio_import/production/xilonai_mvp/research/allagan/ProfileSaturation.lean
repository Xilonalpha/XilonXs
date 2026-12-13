import DualSaturation

/-! These corollaries reuse the finite dual certificates and make their
equality conclusions explicit. Original proofs are not replaced. -/
namespace XILONAI.Transversals
open Finset
open scoped BigOperators
variable {ι α : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
theorem pendent_optimal_saturates_local
    (B : ι → Finset α) (A D : Finset α) (i : ι) (a d0 : α) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (hs : 4 ≤ m) (hsize : Fintype.card ι = m+2)
    (eA : exteriorPalette B A = {a}) (eD : (exteriorPalette B D).card ≤ 1)
    (aLoc : ∀ j, (B j ∩ A).card ≤ 2) (dLoc : ∀ j, (B j ∩ D).card ≤ 2)
    (piv : ∀ z ∈ B i, z ∈ D → z=d0)
    (pLoc : ∀ j, (withoutColor B d0 j \ A).card ≤ m+1)
    (qLoc : ∀ j, j ≠ i → (neutralBlocks B A D j).card ≤ m)
    (rLoc : ∀ j, (neutralBlocks B A D j).card ≤ m+1)
    (hF : ((bothChoices B A D).card:ℝ) =
      ((m:ℝ)+2)^(m+2) - ((m:ℝ)+2)*((m:ℝ)+1)^(m+1) -
      ((m:ℝ)+1)^(m+2) + ((m:ℝ)+1)*(m:ℝ)^(m+1))
    (hD : ((allDoubled B A D).card:ℝ) = ((m:ℝ)+1)^2 * (m:ℝ)^m)
    (hN : ((pendentNormal B A D d0).card:ℝ) =
      ((m:ℝ)+1)*(((m:ℝ)+1)^(m+1)-(m:ℝ)^(m+1)))
    (hS : ((pendentSpecial B A D i a d0).card:ℝ) = (m:ℝ)^(m+1))
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card = Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R ⊆ T)
    (opt : (cover.card:ℝ) = XILONAI.SpecialProfiles.U m) :
    let w := pendentWeight B A D i a d0 ((m:ℝ)+1) (m:ℝ)
    (∀ R ∈ cover, XILONAI.CompletionSaturation.dualLoad
      (targetUniverse B A D) (fun R T => R ⊆ T) w R = 1) ∧
    (∀ T ∈ targetUniverse B A D, 0 < w T → ∃! R, R ∈ cover ∧ R ⊆ T) := by
  classical
  dsimp only
  have mass := pendent_total_of_classes B A D i a d0 m (by omega) bd hAD hdi hdD hao haA hF hD hN hS
  apply XILONAI.CompletionSaturation.exactCover_saturates_minimalTargets cover (targetUniverse B A D) _ ?_ ?_ ?_ (opt.trans mass.symm)
  · intro T _
    exact pendent_weight_nonneg B A D T i a d0 _ _ (by positivity) (by positivity)
  · intro T ht
    exact hcover T ((mem_targetUniverse_iff B A D T bd hAD).mp ht)
  · intro R hr
    unfold XILONAI.CompletionSaturation.dualLoad
    simpa only [Nat.cast_add,Nat.cast_one] using
      pendent_full_capacity B A D R i a d0 (m+1) m bd hAD hdi hdD hao haA
        (hcard R hr) (by omega) (by omega) (by omega) eA eD aLoc dLoc piv pLoc qLoc rLoc

theorem pendent_optimal_saturates
    (B : ι → Finset α) (A D : Finset α) (i : ι) (a d0 : α) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hdi : d0 ∈ B i) (hdD : d0 ∈ D) (hao : Outside B a) (haA : a ∈ A)
    (hs : 4 ≤ m) (hn : Fintype.card ι = m+2)
    (eA : exteriorPalette B A = {a}) (eD : (exteriorPalette B D).card ≤ 1)
    (bs : ∀ j, (B j).card = m+2)
    (a0 : (B i \ A).card = m+2)
    (aS : ∀ j, j ≠ i → (B j \ A).card = m+1)
    (dS : ∀ j, (B j \ D).card = m+1)
    (r0 : (neutralBlocks B A D i).card = m+1)
    (rS : ∀ j, j ≠ i → (neutralBlocks B A D j).card = m)
    (z0 : (B i ∩ A).card = 0)
    (aMark : ∀ j, j ≠ i → (B j ∩ A).card = 1)
    (dMark : ∀ j, j ≠ i → (B j ∩ D).card = 1)
    (piv : ∀ z ∈ B i, z ∈ D → z=d0)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card = Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R ⊆ T)
    (opt : (cover.card:ℝ) = XILONAI.SpecialProfiles.U m) :
    let w := pendentWeight B A D i a d0 ((m:ℝ)+1) (m:ℝ)
    (∀ R ∈ cover, XILONAI.CompletionSaturation.dualLoad
      (targetUniverse B A D) (fun R T => R ⊆ T) w R = 1) ∧
    (∀ T ∈ targetUniverse B A D, 0 < w T → ∃! R, R ∈ cover ∧ R ⊆ T) := by
  classical
  have ps (j : ι) : (withoutColor B d0 j \ A).card = m+1 := by
    by_cases hj : j=i
    · subst j
      have hh : (withoutColor B d0 i \ A) = ((B i \ A).erase d0) := by
        ext z
        simp [withoutColor]
        tauto
      rw [hh,card_erase_of_mem (mem_sdiff.mpr ⟨hdi,fun h => disjoint_left.mp hAD h hdD⟩),a0]
      omega
    · have hnot : d0 ∉ B j := fun h => disjoint_left.mp (bd hj) h hdi
      rw [withoutColor,erase_eq_of_notMem hnot,aS j hj]
  have haL (j : ι) : (B j ∩ A).card ≤ 2 := by
    by_cases hj : j=i
    · simp [hj,z0]
    · simp [aMark j hj]
  have hdL (j : ι) : (B j ∩ D).card ≤ 2 := by
    by_cases hj : j=i
    · subst j
      have hh : B i ∩ D ⊆ {d0} := by
        intro z hz
        exact mem_singleton.mpr (piv z (mem_inter.mp hz).1 (mem_inter.mp hz).2)
      exact (card_le_card hh).trans (by simp)
    · simp [dMark j hj]
  have hrL (j : ι) : (neutralBlocks B A D j).card ≤ m+1 := by
    by_cases hj : j=i
    · simp [hj,r0]
    · simp [rS j hj]
  obtain ⟨hf,hd⟩ :=
    pendent_forced_and_doubled B A D i m bd hAD hn bs a0 aS dS r0 rS z0 aMark dMark
  have nn := pendent_three_counts B A D i a d0 (m+1) m bd hAD hdi hdD hao haA eA
    (by simpa using a0) aS r0 rS ps
  dsimp only at nn
  rw [hn,show m+2-1=m+1 by omega] at nn
  have hhN := congrArg (fun n : ℕ => (n:ℝ)) nn.1
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one] at hhN
  have hN : ((pendentNormal B A D d0).card:ℝ) =
      ((m:ℝ)+1)*(((m:ℝ)+1)^(m+1)-(m:ℝ)^(m+1)) := by linarith
  have hS : ((pendentSpecial B A D i a d0).card:ℝ) = (m:ℝ)^(m+1) := by
    simpa only [Nat.cast_pow] using congrArg (fun n : ℕ => (n:ℝ)) nn.2.1
  exact pendent_optimal_saturates_local B A D i a d0 m bd hAD hdi hdD hao haA hs hn eA eD
    haL hdL piv (fun j => (ps j).le) (fun j h => (rS j h).le)
    hrL hf hd hN hS cover hcard hcover opt

theorem e2_optimal_saturates (B : ι → Finset α) (A D : Finset α) (i : ι) (a d : α) (m : ℕ)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hiA : Disjoint (B i) A) (hiD : Disjoint (B i) D)
    (hs : 4 ≤ m) (hn : Fintype.card ι = m+2)
    (eA : exteriorPalette B A = {a}) (eD : exteriorPalette B D = {d})
    (bs : ∀ j, (B j).card = m+2)
    (a0 : (B i \ A).card = m+2) (d0 : (B i \ D).card = m+2)
    (aS : ∀ j, j ≠ i → (B j \ A).card = m+1)
    (dS : ∀ j, j ≠ i → (B j \ D).card = m+1)
    (r0 : (neutralBlocks B A D i).card = m+2)
    (rS : ∀ j, j ≠ i → (neutralBlocks B A D j).card = m)
    (aMark : ∀ j, j ≠ i → (B j ∩ A).card = 1)
    (dMark : ∀ j, j ≠ i → (B j ∩ D).card = 1)
    (cover : Finset (Finset α))
    (hcard : ∀ R ∈ cover, R.card = Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R ⊆ T)
    (opt : (cover.card:ℝ) = XILONAI.SpecialProfiles.U m) :
    let w := e2Weight B A D ((m:ℝ)+2) (m:ℝ)
    (∀ R ∈ cover, XILONAI.CompletionSaturation.dualLoad
      (targetUniverse B A D) (fun R T => R ⊆ T) w R = 1) ∧
    (∀ T ∈ targetUniverse B A D, 0 < w T → ∃! R, R ∈ cover ∧ R ⊆ T) := by
  classical
  dsimp only
  have za : B i ∩ A = ∅ := disjoint_iff_inter_eq_empty.mp hiA
  have zd : B i ∩ D = ∅ := disjoint_iff_inter_eq_empty.mp hiD
  have mass := e2_ordinaryMass B A D i a d m (by omega) bd hAD hn eA eD bs a0 d0
    aS dS r0 rS (by simp [za]) aMark dMark
  change (∑ T ∈ targetUniverse B A D, e2Weight B A D ((m:ℝ)+2) (m:ℝ) T) =
    XILONAI.SpecialProfiles.U m at mass
  apply XILONAI.CompletionSaturation.exactCover_saturates_minimalTargets cover (targetUniverse B A D) _ ?_ ?_ ?_ (opt.trans mass.symm)
  · intro T ht
    exact e2Weight_nonneg B A D T _ _ (by positivity) (by positivity)
  · intro T ht
    exact hcover T ((mem_targetUniverse_iff B A D T bd hAD).mp ht)
  · intro R hr
    unfold XILONAI.CompletionSaturation.dualLoad
    have ha (j : ι) : (B j ∩ A).card ≤ 2 := by
      by_cases h : j=i
      · simp [h,za]
      · simp [aMark j h]
    have hd (j : ι) : (B j ∩ D).card ≤ 2 := by
      by_cases h : j=i
      · simp [h,zd]
      · simp [dMark j h]
    have hb (j : ι) : (B j).card ≤ Fintype.card ι := by rw [bs j,hn]
    have hq (j : ι) (h : j ≠ i) : (neutralBlocks B A D j).card ≤ Fintype.card ι-2 := by
      rw [rS j h,hn]
      omega
    have htr : Fintype.card ι-2 = m := by rw [hn]; omega
    by_cases h : ∃ z ∈ R, Outside B z
    · have hh := e2_exterior_capacity B A D R i a d bd hAD (hcard R hr) (by omega)
        eA eD hb hq ha hd h
      rw [htr,hn] at hh
      simpa only [Nat.cast_add,Nat.cast_ofNat] using hh
    · have hh := e2_interior_capacity B A D R m bd hAD (hcard R hr)
        (fun z hz hzo => h ⟨z,hz,hzo⟩) (by omega) htr.symm
        (by simp [eA]) (by simp [eD])
        ha hd (fun j => (card_le_card (sdiff_subset : neutralBlocks B A D j ⊆ B j)).trans (hb j))
      simpa only [hn,Nat.cast_add,Nat.cast_ofNat] using hh


#print axioms pendent_optimal_saturates
#print axioms e2_optimal_saturates
end XILONAI.Transversals
