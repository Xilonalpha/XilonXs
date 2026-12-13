import TypeCShape
import TypeCEqualityAll

namespace XILONAI.FiniteTypeC
open Finset XILONAI.LowCollision XILONAI.Transversals
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

theorem type_C_signature_at_threshold (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 6≤m+2) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T)
    (hupper : (cover.card:ℝ) ≤ XILONAI.SpecialProfiles.U m) :
    Disjoint A D ∧ incidenceSignature B A D ∈ ([(0,0),(0,1),(1,0)] : List (ℕ × ℕ)) := by
  obtain ⟨disj,h⟩ := type_C_at_threshold_all B A D m hm hn bd bs ha hd cover hcard hcover hupper
  refine ⟨disj,?_⟩
  have use (P Q : Finset α) (hP : blockProfile B P Q ∈ attainingProfiles) :
      incidenceSignature B P Q ∈ ([(0,0),(0,1),(1,0)] : List (ℕ × ℕ)) := by
    rcases signature_from_profile B P Q hP with ⟨_,hs⟩ | ⟨_,hs⟩ | ⟨_,hs⟩ <;> simp [hs]
  rcases h with h | h
  · exact use A D h
  · simpa only [incidenceSignature_swap B A D] using use D A h

#print axioms type_C_signature_at_threshold
end XILONAI.FiniteTypeC
