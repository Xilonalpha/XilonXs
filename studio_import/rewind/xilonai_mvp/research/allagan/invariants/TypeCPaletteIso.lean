import TypeCGlue
import TypeCBaseIsoThreshold

namespace XILONAI.FiniteTypeC
open Finset XILONAI.LowCollision XILONAI.Transversals
variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq β]

/-- Isomorphism of the two-center base, with oriented centers and no data
about the right-hand completion. -/
structure PaletteIso (B : ι → Finset α) (A D : Finset α)
    (B' : κ → Finset β) (A' D' : Finset β) where
  blocks : ι ≃ κ
  colors : ActiveColor B A D ≃ ActiveColor B' A' D'
  preservesB : ∀ i x, x.val ∈ B i ↔ (colors x).val ∈ B' (blocks i)
  preservesA : ∀ x, x.val ∈ A ↔ (colors x).val ∈ A'
  preservesD : ∀ x, x.val ∈ D ↔ (colors x).val ∈ D'

def BasePaletteIso (B : ι → Finset α) (A D : Finset α)
    (B' : κ → Finset β) (A' D' : Finset β) : Prop :=
  Nonempty (PaletteIso B A D B' A' D') ∨ Nonempty (PaletteIso B A D B' D' A')

noncomputable def AtomIso.asPaletteIso {B : ι → Finset α} {A D : Finset α}
    {B' : κ → Finset β} {A' D' : Finset β} (E : AtomIso B A D B' A' D')
    (bd : Pairwise fun i j => Disjoint (B i) (B j)) (ad : Disjoint A D)
    (bd' : Pairwise fun i j => Disjoint (B' i) (B' j)) (ad' : Disjoint A' D') :
    PaletteIso B A D B' A' D' where
  blocks := E.blocks
  colors := E.onPalette bd ad bd' ad'
  preservesB i x := (E.onPalette_preserves bd ad bd' ad' x).1 i
  preservesA x := (E.onPalette_preserves bd ad bd' ad' x).2.1
  preservesD x := (E.onPalette_preserves bd ad bd' ad' x).2.2

private def liftIntersection (B : ι → Finset α) (A D T : Finset α) (i : ι) :
    ↥(B i ∩ T) ≃ {x : ActiveColor B A D // x.val ∈ B i ∩ T} where
  toFun x := ⟨⟨x.val, .inl ⟨i,(mem_inter.mp x.2).1⟩⟩,x.2⟩
  invFun x := ⟨x.val.val,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem PaletteIso.signature_eq {B : ι → Finset α} {A D : Finset α}
    {B' : κ → Finset β} {A' D' : Finset β} (E : PaletteIso B A D B' A' D') :
    incidenceSignature B A D = incidenceSignature B' A' D' := by
  apply incidenceSignature_reindex B A D B' A' D' E.blocks
  intro i
  have count (T : Finset α) (T' : Finset β)
      (hp : ∀ x, x.val ∈ T ↔ (E.colors x).val ∈ T') :
      inc B T i = inc B' T' (E.blocks i) := by
    let mid : {x : ActiveColor B A D // x.val ∈ B i ∩ T} ≃
        {y : ActiveColor B' A' D' // y.val ∈ B' (E.blocks i) ∩ T'} :=
      Equiv.subtypeEquiv E.colors (fun x => by
      simp only [mem_inter]
      exact and_congr (E.preservesB i x) (hp x))
    have hc := Fintype.card_congr
      ((liftIntersection B A D T i).trans
        (mid.trans (liftIntersection B' A' D' T' (E.blocks i)).symm))
    simpa only [Fintype.card_coe,inc] using hc
  rw [count A A' E.preservesA,count D D' E.preservesD]

theorem signature_eq_iff_basePaletteIso_at_threshold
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
    incidenceSignature B A D = incidenceSignature B' A' D' ↔ BasePaletteIso B A D B' A' D' := by
  constructor
  · intro equiv
    obtain ⟨ad,_⟩ := type_C_at_threshold_all B A D m hm hι bd bs ha hd C hc hC hu
    obtain ⟨ad',_⟩ := type_C_at_threshold_all B' A' D' m hm hκ bd' bs' ha' hd' C' hc' hC' hu'
    have h := (signature_eq_iff_baseAtomIso_at_threshold B A D B' A' D' m hm hι hκ
      bd bd' bs bs' ha hd ha' hd' C C' hc hc' hC hC' hu hu').mp equiv
    unfold BaseAtomIso at h
    rcases h with he | he <;> obtain ⟨e⟩ := he
    · exact .inl ⟨e.asPaletteIso bd ad bd' ad'⟩
    · exact .inr ⟨e.asPaletteIso bd ad bd' ad'.symm⟩
  · intro h
    unfold BasePaletteIso at h
    rcases h with he | he <;> obtain ⟨e⟩ := he
    · exact e.signature_eq
    · simpa only [incidenceSignature_swap B' A' D'] using e.signature_eq

#print axioms PaletteIso.signature_eq
#print axioms signature_eq_iff_basePaletteIso_at_threshold
end XILONAI.FiniteTypeC
