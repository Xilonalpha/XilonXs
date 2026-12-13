import TypeCBaseIso
import TypeCEqualityAll

namespace XILONAI.FiniteTypeC
open Finset XILONAI.LowCollision XILONAI.Transversals
variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq β]

theorem signature_eq_iff_baseAtomIso_at_threshold
    (B : ι → Finset α) (A D : Finset α)
    (B' : κ → Finset β) (A' D' : Finset β) (m : ℕ) (hm : 6 ≤ m+2)
    (hι : Fintype.card ι=m+2) (hκ : Fintype.card κ=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bd' : Pairwise fun i j => Disjoint (B' i) (B' j))
    (bs : ∀ i, (B i).card=m+2) (bs' : ∀ i, (B' i).card=m+2)
    (ha : A.card=m+2) (hd : D.card=m+2) (ha' : A'.card=m+2) (hd' : D'.card=m+2)
    (C : Finset (Finset α)) (C' : Finset (Finset β))
    (hc : ∀ R ∈ C, R.card=Fintype.card ι) (hc' : ∀ R ∈ C', R.card=Fintype.card κ)
    (hC : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ C, R⊆T)
    (hC' : ∀ T, MinHit (Lists B' A' D') T → ∃ R ∈ C', R⊆T)
    (hu : (C.card:ℝ) ≤ XILONAI.SpecialProfiles.U m)
    (hu' : (C'.card:ℝ) ≤ XILONAI.SpecialProfiles.U m) :
    incidenceSignature B A D = incidenceSignature B' A' D' ↔ BaseAtomIso B A D B' A' D' := by
  obtain ⟨disj,h⟩ := type_C_at_threshold_all B A D m hm hι bd bs ha hd C hc hC hu
  obtain ⟨disj',h'⟩ := type_C_at_threshold_all B' A' D' m hm hκ bd' bs' ha' hd' C' hc' hC' hu'
  exact signature_eq_iff_baseAtomIso B A D B' A' D' _ (hι.trans hκ.symm) bs bs' disj disj' h h'

#print axioms signature_eq_iff_baseAtomIso_at_threshold
end XILONAI.FiniteTypeC
