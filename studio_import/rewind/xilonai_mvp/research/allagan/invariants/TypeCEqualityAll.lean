import PairVerified
import EqualityFilter
import TypeCEqualityAbove18

namespace XILONAI.FiniteTypeC
open Finset XILONAI.LowCollision XILONAI.Transversals XILONAI.WeightedExtension
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

theorem type_C_cover_six_to_eight_equality (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : m+2=6 ∨ m+2=7 ∨ m+2=8) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T) (hupper : (cover.card:ℝ) ≤ XILONAI.SpecialProfiles.U m) :
    Disjoint A D ∧ (blockProfile B A D ∈ attainingProfiles ∨ blockProfile B D A ∈ attainingProfiles) := by
  classical
  have H := type_C_cover_reduction B A D m (by omega) hn bd bs ha hd cover hcard hcover
    (fun j l => finite_six_to_eight_mass (m+2) j l hm)
  rcases H with h | ⟨hAD,h | h⟩
  · exact (not_lt_of_ge hupper h).elim
  · exact ⟨hAD, Or.inl (special_at_threshold B A D m (by omega) hn bs bd hAD h cover hcard hcover hupper)⟩
  · exact ⟨hAD, Or.inr (special_at_threshold B D A m (by omega) hn bs bd hAD.symm h cover hcard ((cover_swap_centers B A D cover).mp hcover) hupper)⟩


theorem type_C_cut_cover_equality (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 6≤m+2) (hm' : m+2≤17) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T)
    (cert : checkCut (m+2)=true) (hupper : (cover.card:ℝ) ≤ XILONAI.SpecialProfiles.U m) :
    Disjoint A D ∧ (blockProfile B A D ∈ attainingProfiles ∨ blockProfile B D A ∈ attainingProfiles) := by
  classical
  have H := type_C_cover_reduction B A D m (by omega) hn bd bs ha hd cover hcard hcover
    (fun j l => cut_cover_certificate (m+2) j l hm hm' cert)
  rcases H with h | ⟨hAD,h | h⟩
  · exact (not_lt_of_ge hupper h).elim
  · exact ⟨hAD, Or.inl (special_at_threshold B A D m (by omega) hn bs bd hAD h cover hcard hcover hupper)⟩
  · exact ⟨hAD, Or.inr (special_at_threshold B D A m (by omega) hn bs bd hAD.symm h cover hcard ((cover_swap_centers B A D cover).mp hcover) hupper)⟩


theorem type_C_suffix_cover_equality (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 6≤m+2) (hm' : m+2≤17) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T)
    (cert : checkSuffix (m+2)=true) (hupper : (cover.card:ℝ) ≤ XILONAI.SpecialProfiles.U m) :
    Disjoint A D ∧ (blockProfile B A D ∈ attainingProfiles ∨ blockProfile B D A ∈ attainingProfiles) := by
  classical
  have H := type_C_cover_reduction B A D m (by omega) hn bd bs ha hd cover hcard hcover
    (fun j l => suffix_cover_certificate (m+2) j l hm hm' cert)
  rcases H with h | ⟨hAD,h | h⟩
  · exact (not_lt_of_ge hupper h).elim
  · exact ⟨hAD, Or.inl (special_at_threshold B A D m (by omega) hn bs bd hAD h cover hcard hcover hupper)⟩
  · exact ⟨hAD, Or.inr (special_at_threshold B D A m (by omega) hn bs bd hAD.symm h cover hcard ((cover_swap_centers B A D cover).mp hcover) hupper)⟩


theorem type_C_pair_cover_equality (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 12≤m+2) (hm' : m+2≤17) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T)
    (allowed : List (List (ℕ×ℕ))) (hp : checkPairs (m+2) allowed=true)
    (hrestore : allowed.all (restoreProfile (m+2))=true) (hupper : (cover.card:ℝ) ≤ XILONAI.SpecialProfiles.U m) :
    Disjoint A D ∧ (blockProfile B A D ∈ attainingProfiles ∨ blockProfile B D A ∈ attainingProfiles) := by
  classical
  let s := m+2
  let l := geoRows B A D
  let j := extMass B (A∩D)
  have hs : 0<s := by dsimp [s]; omega
  have hF (i : Sum ι Bool) : ((Lists B A D) i).card ≤ s := by
    rcases i with i | i
    · exact (bs i).le
    · cases i
      · exact ha.le
      · exact hd.le
  have K := weighted_completion (Lists B A D) s hs hF cover
    (by simpa only [hn] using hcard) hcover
  have Hs : 0<(s:ℝ) := by positivity
  have S : (s:ℝ)=(m:ℝ)+2 := by simp [s]
  have hW : combinatorialWeight s (Lists B A D) ≤ (XilonGrid.normalizedCanonical s:ℝ) := by
    have H := K.trans hupper
    rw [U_eq_normalized_mul m (by omega),←S] at H
    exact (mul_le_mul_iff_left₀ (pow_pos Hs _)).mp H
  obtain ⟨hl,hr,hU,hV,hJ⟩ := geo_feasible B A D s hn bs bd ha hd
  obtain ⟨hpair,hmass⟩ := geometry_pair_bound B A D s hs bs bd ha hd hm hm' hW
  have QT : ((pairThreshold s:ℤ):ℝ)=(XilonGrid.normalizedCanonical s:ℝ)*(s:ℝ)^(s+3) := by
    rw [normalized_limit s 3 hs]
    unfold pairThreshold limit
    push_cast
    ring
  have hQ : pairScore s (moment s (l.map (saturate s)))≤pairThreshold s := by
    have J : ((pairScore s (moment s (l.map (saturate s))):ℤ):ℝ)≤(pairThreshold s:ℝ) := by
      rw [QT]
      calc
        _ ≤ (s:ℝ)^((l.map (saturate s)).length+3)*combinatorialWeight s (Lists B A D) := hpair
        _ ≤ _ := by rw [List.length_map,show l.length=s from hl,mul_comm (XilonGrid.normalizedCanonical s:ℝ)]
                    exact mul_le_mul_of_nonneg_left hW (by positivity)
    exact_mod_cast J
  have Q := below_pair_or_restore s j allowed l (by dsimp [s]; omega) hm' hl hr hU hV hJ
    (by simpa only [U_saturate,V_saturate] using hmass) hQ hp hrestore
  rcases Q with hstrict | hexc
  · have H := score_above_implies_weight_above s j l hs _ hstrict
    have G : (limit s:ℝ)/(s:ℝ)^(l.length+2) = (XilonGrid.normalizedCanonical s:ℝ) := by
      apply (div_eq_iff (pow_ne_zero _ Hs.ne')).2
      rw [show l.length=s from hl,normalized_limit s 2 hs]
      unfold limit
      push_cast
      rfl
    rw [G,←geometry_weight B A D s hs bs bd ha hd] at H
    exact (not_lt_of_ge hW H).elim
  · by_cases order : U l≤V l
    · have hh := exception_geometry B A D s bd ha hd (by simpa [orient,order,l,j] using hexc)
      exact ⟨hh.1, Or.inl (special_at_threshold B A D m (by omega) hn bs bd hh.1 hh.2 cover hcard hcover hupper)⟩
    · have swap : l.map Row.swap=geoRows B D A := by
        simp [l,geoRows,geoRow,Row.swap,List.map_map,Function.comp_def,inter_comm A D]
      have hh := exception_geometry B D A s bd hd ha
        (by simpa only [orient,if_neg order,swap,j,inter_comm A D] using hexc)
      exact ⟨hh.1.symm, Or.inr (special_at_threshold B D A m (by omega) hn bs bd hh.1 hh.2 cover hcard
        ((cover_swap_centers B A D cover).mp hcover) hupper)⟩


theorem type_C_at_threshold_all (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 6≤m+2) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T)
    (hupper : (cover.card:ℝ) ≤ XILONAI.SpecialProfiles.U m) :
    Disjoint A D ∧ (blockProfile B A D ∈ attainingProfiles ∨ blockProfile B D A ∈ attainingProfiles) := by
  by_cases large : 18≤m+2
  · exact type_C_at_threshold_above18 B A D m large hn bd bs ha hd cover hcard hcover hupper
  by_cases small : m+2≤8
  · exact type_C_cover_six_to_eight_equality B A D m (by omega) hn bd bs ha hd cover hcard hcover hupper
  by_cases H9 : m+2=9
  · exact type_C_cut_cover_equality B A D m hm (by omega) hn bd bs ha hd cover hcard hcover
      (by simpa only [H9] using checkCut9) hupper
  by_cases H10 : m+2=10
  · exact type_C_cut_cover_equality B A D m hm (by omega) hn bd bs ha hd cover hcard hcover
      (by simpa only [H10] using checkCut10) hupper
  by_cases H11 : m+2=11
  · exact type_C_cut_cover_equality B A D m hm (by omega) hn bd bs ha hd cover hcard hcover
      (by simpa only [H11] using checkCut11) hupper
  by_cases H12 : m+2=12
  · exact type_C_cut_cover_equality B A D m hm (by omega) hn bd bs ha hd cover hcard hcover
      (by simpa only [H12] using checkCut12) hupper
  by_cases H13 : m+2=13
  · exact type_C_suffix_cover_equality B A D m hm (by omega) hn bd bs ha hd cover hcard hcover
      (by simpa only [H13] using checkSuffix13) hupper
  by_cases H14 : m+2=14
  · exact type_C_pair_cover_equality B A D m (by omega) (by omega) hn bd bs ha hd cover hcard hcover relaxed14
      (by simpa only [H14] using pairs14) (by simpa only [H14] using restore14) hupper
  by_cases H15 : m+2=15
  · exact type_C_pair_cover_equality B A D m (by omega) (by omega) hn bd bs ha hd cover hcard hcover relaxed15
      (by simpa only [H15] using pairs15) (by simpa only [H15] using restore15) hupper
  by_cases H16 : m+2=16
  · exact type_C_pair_cover_equality B A D m (by omega) (by omega) hn bd bs ha hd cover hcard hcover relaxed16
      (by simpa only [H16] using pairs16) (by simpa only [H16] using restore16) hupper
  by_cases H17 : m+2=17
  · exact type_C_pair_cover_equality B A D m (by omega) (by omega) hn bd bs ha hd cover hcard hcover relaxed17
      (by simpa only [H17] using pairs17_from_chunks) (by simpa only [H17] using restore17) hupper
  omega

#print axioms type_C_at_threshold_all
end XILONAI.FiniteTypeC
