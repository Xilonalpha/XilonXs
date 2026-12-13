import TypeCAbove18
import DispersedClosed

namespace XILONAI.LowCollision
open Finset XILONAI.Transversals XILONAI.WeightedExtension XILONAI.PositiveSource XilonOverlap XilonDispersed XilonGrid
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

theorem type_C_medium_at_threshold (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 18≤m+2) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (hcap : ∀ i, ((inc B A i:ℝ)+(inc B D i:ℝ))/((m:ℝ)+2)≤3/4)
    (hentry : (∃ i, (m+2≤22 ∧ cap (m+2) < inc B A i+inc B D i) ∨
      (23≤m+2 ∧ (517:ℝ)/1000 < ((inc B A i:ℝ)+(inc B D i:ℝ))/((m:ℝ)+2))) →
      ((extMass B A:ℝ)/((m:ℝ)+2)≤9/25 ∧ (extMass B D:ℝ)/((m:ℝ)+2)≤9/25))
    (cover : Finset (Finset α))
    (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T)
    (hupper : (cover.card:ℝ) ≤ XILONAI.SpecialProfiles.U m) :
    Disjoint A D ∧ (blockProfile B A D ∈ attainingProfiles ∨ blockProfile B D A ∈ attainingProfiles) := by
  classical
  by_cases h : ∃ i, (m+2≤22 ∧ cap (m+2) < inc B A i+inc B D i) ∨
      (23≤m+2 ∧ (517:ℝ)/1000 < ((inc B A i:ℝ)+(inc B D i:ℝ))/((m:ℝ)+2))
  · let S : ℝ := ((m+2:ℕ):ℝ)
    let a := 1-(extMass B A:ℝ)/S
    let b := 1-(extMass B D:ℝ)/S
    have hs : 0<S := by positivity
    have cS : S=(m:ℝ)+2 := by simp [S]
    obtain ⟨hea,hed⟩ := hentry h
    rw [←cS] at hea hed
    have hsum (T : Finset α) (hT : T.card=m+2) :
        (∑ i,(inc B T i:ℝ)/S) = 1-(extMass B T:ℝ)/S := by
      have H := center_balance B T bd
      rw [hT] at H
      have H' : (extMass B T:ℝ)+∑ i,(inc B T i:ℝ)=S := by dsimp [S]; exact_mod_cast H
      simp only [div_eq_mul_inv,←Finset.sum_mul]
      field_simp [hs.ne']
      linarith only [H']
    have hgt := moderate_natural_route (Finset.univ : Finset ι)
      (inc B A) (inc B D) (inc B (A∩D)) (m+2) a b ((extMass B (A∩D):ℝ)/S) hm
      (by dsimp [a]; linarith only [hea]) (sub_le_self _ (div_nonneg (by positivity) hs.le))
      (by dsimp [b]; linarith only [hed]) (sub_le_self _ (div_nonneg (by positivity) hs.le))
      (hsum A ha) (hsum D hd) (div_nonneg (by positivity) hs.le)
      (fun i _ => card_le_card (fun z hz =>
        mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp (mem_inter.mp hz).2).1⟩))
      (fun i _ => card_le_card (fun z hz =>
        mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp (mem_inter.mp hz).2).2⟩))
      (fun i _ => by simpa only [Nat.cast_add,Nat.cast_ofNat] using hcap i)
      (by simpa only [Nat.cast_add,Nat.cast_ofNat,mem_univ,true_and] using h)
    have hLists (i : Sum ι Bool) : ((Lists B A D) i).card≤m+2 := by
      rcases i with i | i
      · exact (bs i).le
      · cases i
        · exact ha.le
        · exact hd.le
    have H := weighted_completion (Lists B A D) (m+2) (by omega) hLists cover
      (by simpa only [hn] using hcard) hcover
    rw [eq18_combinatorial B A D (m+2) (by omega) bd bs] at H
    exfalso
    have hstrict : XILONAI.SpecialProfiles.U m < (cover.card:ℝ) := by
      rw [U_eq_normalized_mul m (by omega),←cS]
      exact (mul_lt_mul_of_pos_right hgt (pow_pos hs _)).trans_le H
    exact (not_lt_of_ge hupper) hstrict
  · have hsmall : m+2≤22 → ∀ i, inc B A i+inc B D i≤cap (m+2) := by
      intro hh i
      by_contra! hh'
      exact h ⟨i,.inl ⟨hh,hh'⟩⟩
    have hlarge : 23≤m+2 → ∀ i, ((inc B A i:ℝ)+(inc B D i:ℝ))/((m:ℝ)+2)≤517/1000 := by
      intro hh i
      by_contra! hh'
      exact h ⟨i,.inr ⟨hh,hh'⟩⟩
    exact dispersed_type_C_at_threshold B A D m hm hn bd bs ha hd hsmall hlarge cover hcard hcover hupper


theorem type_C_at_threshold_above18 (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 18≤m+2) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (cover : Finset (Finset α))
    (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T)
    (hupper : (cover.card:ℝ) ≤ XILONAI.SpecialProfiles.U m) :
    Disjoint A D ∧ (blockProfile B A D ∈ attainingProfiles ∨ blockProfile B D A ∈ attainingProfiles) := by
  classical
  let S : ℝ := ((m+2:ℕ):ℝ)
  let a := 1-(extMass B A:ℝ)/S
  let b := 1-(extMass B D:ℝ)/S
  let μ := (extMass B (A∩D):ℝ)/S
  let x := fun i => (inc B A i:ℝ)/S
  let y := fun i => (inc B D i:ℝ)/S
  let g := fun i => (inc B (A∩D) i:ℝ)/S
  let W := weight (Finset.univ : Finset ι) x y g a b μ
  have hs : 0<S := by positivity
  have cS : S=(m:ℝ)+2 := by simp [S]
  have hsum (T : Finset α) (hT : T.card=m+2) :
        (∑ i,(inc B T i:ℝ)/S) = 1-(extMass B T:ℝ)/S := by
    have H := center_balance B T bd
    rw [hT] at H
    have H' : (extMass B T:ℝ)+∑ i,(inc B T i:ℝ)=S := by dsimp [S]; exact_mod_cast H
    simp only [div_eq_mul_inv,←Finset.sum_mul]
    field_simp [hs.ne']
    linarith only [H']
  have hx (i : ι) : 0≤x i ∧ x i≤1 := by
    refine ⟨div_nonneg (by positivity) hs.le,(div_le_iff₀ hs).2 ?_⟩
    have hh : inc B A i≤m+2 := (card_le_card inter_subset_left).trans_eq (bs i)
    simp only [one_mul,S]
    exact_mod_cast hh
  have hy (i : ι) : 0≤y i ∧ y i≤1 := by
    refine ⟨div_nonneg (by positivity) hs.le,(div_le_iff₀ hs).2 ?_⟩
    have hh : inc B D i≤m+2 := (card_le_card inter_subset_left).trans_eq (bs i)
    simp only [one_mul,S]
    exact_mod_cast hh
  have haA : 0≤a ∧ a≤1 := ⟨by change 0≤1-(extMass B A:ℝ)/S; rw [←hsum A ha]; exact sum_nonneg (fun i _ => (hx i).1),
    sub_le_self _ (div_nonneg (by positivity) hs.le)⟩
  have hbD : 0≤b ∧ b≤1 := ⟨by change 0≤1-(extMass B D:ℝ)/S; rw [←hsum D hd]; exact sum_nonneg (fun i _ => (hy i).1),
    sub_le_self _ (div_nonneg (by positivity) hs.le)⟩
  have hF (i : Sum ι Bool) : ((Lists B A D) i).card≤m+2 := by
    rcases i with i | i
    · exact (bs i).le
    · cases i
      · exact ha.le
      · exact hd.le
  have HW := weighted_completion (Lists B A D) (m+2) (by omega) hF cover (by simpa only [hn] using hcard) hcover
  rw [eq18_combinatorial B A D (m+2) (by omega) bd bs] at HW
  change W*S^(m+2)≤(cover.card:ℝ) at HW
  have hh : W≤(normalizedCanonical (m+2):ℝ) := by
    have H := HW.trans hupper
    rw [U_eq_normalized_mul m (by omega),←cS] at H
    exact (mul_le_mul_iff_left₀ (pow_pos hs _)).mp H
  have ⟨hleft,hright⟩ := center_entry_all (m+2) hm a b W haA hbD hh
    (geometric_nonpositive B A D (m+2) (by omega) bd bs ha hd)
    (geometric_positive_general B A D (m+2) (by omega) bd ha hd bs)
  have hμ : 0≤μ := div_nonneg (by positivity) hs.le
  have hg (i : ι) : sat x y i≤g i ∧ g i≤x i ∧ g i≤y i := by
    refine ⟨?_,?_,?_⟩
    · apply max_le _ (div_nonneg (by positivity) hs.le)
      have H := rho_eq_neutral_card B A D (m+2) (by omega) i (bs i)
      change rho x y g i = _ at H
      have H' : 0≤rho x y g i := H ▸ div_nonneg (by positivity) hs.le
      unfold rho at H'
      linarith only [H']
    · apply div_le_div_of_nonneg_right _ hs.le
      exact_mod_cast (show inc B (A∩D) i ≤ inc B A i from card_le_card (fun z hz =>
        mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp (mem_inter.mp hz).2).1⟩))
    · apply div_le_div_of_nonneg_right _ hs.le
      exact_mod_cast (show inc B (A∩D) i ≤ inc B D i from card_le_card (fun z hz =>
        mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp (mem_inter.mp hz).2).2⟩))
  by_cases hOne : ∀ i,x i+y i≤1
  · by_cases hcap : ∀ i,x i+y i≤3/4
    · apply type_C_medium_at_threshold B A D m hm hn bd bs ha hd _ _ cover hcard hcover hupper
      · intro i
        simpa only [x,y,←cS,←add_div] using hcap i
      · intro _
        rw [←cS]
        constructor
        · dsimp [a] at hleft; linarith only [hleft]
        · dsimp [b] at hright; linarith only [hright]
    · push Not at hcap
      obtain ⟨i,hi⟩ := hcap
      have H := heavy_data_excludes Finset.univ x y a b (fun i _ => (hx i).1) (fun i _ => (hy i).1)
        (fun i _ => hOne i) (hsum A ha) (hsum D hd) hleft haA.2 hright hbD.2
        i (mem_univ i) hi (m+2) hm
      have Q := reduced_le_overlap Finset.univ x y g a b μ (fun i _ => (hx i).1) (fun i _ => (hy i).1)
        (fun i _ => hOne i) haA hbD (by linarith only [hleft,hright]) hμ
        (fun i _ => (le_max_right _ _).trans (hg i).1)
        (fun i _ => (hg i).2.1) (fun i _ => (hg i).2.2)
      exfalso
      exact (not_lt_of_ge hh) (H.trans_le Q)
  · push Not at hOne
    obtain ⟨i,hi⟩ := hOne
    have hother (j : ι) (hj : j∈(Finset.univ : Finset ι).erase i) : x j+y j≤1 := by
      have H₀ := add_sum_erase (Finset.univ : Finset ι) x (mem_univ i)
      have H₁ := add_sum_erase (Finset.univ : Finset ι) y (mem_univ i)
      have Hx := single_le_sum (f:=x) (fun k _ => (hx k).1) hj
      have Hy := single_le_sum (f:=y) (fun k _ => (hy k).1) hj
      have hxT : (∑ j,x j)=a := hsum A ha
      have hyT : (∑ j,y j)=b := hsum D hd
      linarith only [H₀,H₁,Hx,Hy,hi,hxT,hyT,haA.2,hbD.2]
    exfalso
    exact (not_lt_of_ge hh) (frozen_original_excludes Finset.univ x y g a b μ (m+2) hm
      i (mem_univ i) (fun i _ => hx i) (fun i _ => hy i) haA hbD (hsum A ha) (hsum D hd)
      (fun i _ => hg i) hμ hother (.inl hi.le))


#print axioms type_C_at_threshold_above18
end XILONAI.LowCollision
