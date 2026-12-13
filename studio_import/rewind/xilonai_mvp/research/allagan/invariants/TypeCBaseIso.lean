import TypeCShape

namespace XILONAI.FiniteTypeC
open Finset XILONAI.LowCollision XILONAI.Transversals XilonDispersed

variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq β]

/-- Piecewise isomorphism of an oriented base. The pieces are the actual color
atoms, not merely their cardinalities. For disjoint blocks and centers these
atoms partition the active palette. -/
structure AtomIso (B : ι → Finset α) (A D : Finset α)
    (B' : κ → Finset β) (A' D' : Finset β) where
  blocks : ι ≃ κ
  first : ∀ i, (B i ∩ A : Finset α) ≃ (B' (blocks i) ∩ A' : Finset β)
  second : ∀ i, (B i ∩ D : Finset α) ≃ (B' (blocks i) ∩ D' : Finset β)
  neutral : ∀ i, neutralBlocks B A D i ≃ neutralBlocks B' A' D' (blocks i)
  outsideFirst : exteriorPalette B A ≃ exteriorPalette B' A'
  outsideSecond : exteriorPalette B D ≃ exteriorPalette B' D'

def BaseAtomIso (B : ι → Finset α) (A D : Finset α)
    (B' : κ → Finset β) (A' D' : Finset β) : Prop :=
  Nonempty (AtomIso B A D B' A' D') ∨ Nonempty (AtomIso B A D B' D' A')

theorem AtomIso.signature_eq {B : ι → Finset α} {A D : Finset α}
    {B' : κ → Finset β} {A' D' : Finset β} (e : AtomIso B A D B' A' D') :
    incidenceSignature B A D = incidenceSignature B' A' D' := by
  apply incidenceSignature_reindex B A D B' A' D' e.blocks
  intro i
  have ha := Fintype.card_congr (e.first i)
  have hd := Fintype.card_congr (e.second i)
  simp only [Fintype.card_coe] at ha hd
  exact congrArg₂ (· + ·) ha hd

omit [Fintype ι] in
private theorem neutral_count (B : ι → Finset α) (A D : Finset α) (i : ι)
    (h : Disjoint A D) :
    (neutralBlocks B A D i).card + inc B A i + inc B D i = (B i).card := by
  unfold neutralBlocks inc
  have H := card_sdiff_add_card_inter (B i) (A ∪ D)
  rw [inter_union_distrib_left, card_union_of_disjoint] at H
  · omega
  · exact h.mono inter_subset_right inter_subset_right

private noncomputable def finsetEquiv (S : Finset α) (T : Finset β)
    (h : S.card = T.card) : S ≃ T :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using h)

private theorem row_alignment (u v : ι → ℕ) (u' v' : κ → ℕ) (e : ι ≃ κ)
    (rows : List (ℕ × ℕ)) (r : rows = [] ∨ ∃ p, rows = [p])
    (h : sorted (irregularRows univ u v) = rows)
    (h' : sorted (irregularRows univ u' v') = rows) :
    ∃ e' : ι ≃ κ, ∀ i, (u i,v i) = (u' (e' i),v' (e' i)) := by
  classical
  rcases r with rfl | ⟨p,rfl⟩
  · exact ⟨e,fun i => (profile_nil _ _ _ h i (mem_univ i)).trans
      (profile_nil _ _ _ h' (e i) (mem_univ (e i))).symm⟩
  · obtain ⟨j,_,hj,hrest⟩ := profile_one _ _ _ p h
    obtain ⟨k,_,hk,hrest'⟩ := profile_one _ _ _ p h'
    let e' := e.trans (Equiv.swap (e j) k)
    have he : e' j = k := by simp [e']
    refine ⟨e',fun i => ?_⟩
    by_cases q : i=j
    · rw [q,he,hj,hk]
    · have r : e' i ≠ k := fun HH => q (e'.injective (HH.trans he.symm))
      exact (hrest i (mem_univ i) q).trans (hrest' (e' i) (mem_univ _) r).symm

theorem atomIso_from_profile_eq (B : ι → Finset α) (A D : Finset α)
    (B' : κ → Finset β) (A' D' : Finset β) (s : ℕ)
    (hs : Fintype.card ι = Fintype.card κ)
    (hb : ∀ i, (B i).card = s) (hb' : ∀ j, (B' j).card = s)
    (disj : Disjoint A D) (disj' : Disjoint A' D')
    (h : blockProfile B A D ∈ attainingProfiles)
    (eq : blockProfile B A D = blockProfile B' A' D') :
    Nonempty (AtomIso B A D B' A' D') := by
  classical
  let rows := sorted (irregularRows univ (inc B A) (inc B D))
  have erows : rows = sorted (irregularRows univ (inc B' A') (inc B' D')) :=
    congrArg (fun p => p.2.2) eq
  have rx : rows = [] ∨ ∃ p, rows = [p] := by
    rcases signature_from_profile B A D h with H | H | H
    · exact Or.inl (congrArg (fun p => p.2.2) H.1)
    · exact Or.inr ⟨(0,1),congrArg (fun p => p.2.2) H.1⟩
    · exact Or.inr ⟨(0,0),congrArg (fun p => p.2.2) H.1⟩
  obtain ⟨e,he⟩ := row_alignment (inc B A) (inc B D) (inc B' A') (inc B' D')
    (Fintype.equivOfCardEq hs) rows rx rfl erows.symm
  have ea i : inc B A i = inc B' A' (e i) := congrArg Prod.fst (he i)
  have ed i : inc B D i = inc B' D' (e i) := congrArg Prod.snd (he i)
  refine ⟨⟨e,fun i => finsetEquiv _ _ (ea i), fun i => finsetEquiv _ _ (ed i),
    fun i => finsetEquiv _ _ ?_, finsetEquiv _ _ (congrArg Prod.fst eq),
    finsetEquiv _ _ (congrArg (fun p => p.2.1) eq)⟩⟩
  have n := neutral_count B A D i disj
  have n' := neutral_count B' A' D' (e i) disj'
  rw [ea i,ed i,hb i] at n
  rw [hb' (e i)] at n'
  omega

private theorem profile_eq_from_signature_eq {B : ι → Finset α} {A D : Finset α}
    {B' : κ → Finset β} {A' D' : Finset β}
    (h : blockProfile B A D ∈ attainingProfiles) (h' : blockProfile B' A' D' ∈ attainingProfiles)
    (eq : incidenceSignature B A D = incidenceSignature B' A' D') :
    blockProfile B A D = blockProfile B' A' D' := by
  rcases signature_from_profile B A D h with H | H | H <;>
    rcases signature_from_profile B' A' D' h' with J | J | J
  all_goals first | exact H.1.trans J.1.symm | (rw [H.2,J.2] at eq; norm_num at eq)

theorem signature_eq_iff_baseAtomIso (B : ι → Finset α) (A D : Finset α)
    (B' : κ → Finset β) (A' D' : Finset β) (s : ℕ)
    (hs : Fintype.card ι = Fintype.card κ)
    (hb : ∀ i, (B i).card = s) (hb' : ∀ j, (B' j).card = s)
    (disj : Disjoint A D) (disj' : Disjoint A' D')
    (h : blockProfile B A D ∈ attainingProfiles ∨ blockProfile B D A ∈ attainingProfiles)
    (h' : blockProfile B' A' D' ∈ attainingProfiles ∨ blockProfile B' D' A' ∈ attainingProfiles) :
    incidenceSignature B A D = incidenceSignature B' A' D' ↔ BaseAtomIso B A D B' A' D' := by
  constructor
  · intro eq
    rcases h with h | h <;> rcases h' with h' | h'
    · exact .inl (atomIso_from_profile_eq B A D B' A' D' s hs hb hb' disj disj' h
        (profile_eq_from_signature_eq h h' eq))
    · exact .inr (atomIso_from_profile_eq B A D B' D' A' s hs hb hb' disj disj'.symm h
        (profile_eq_from_signature_eq h h' (by rwa [incidenceSignature_swap B' A' D'])))
    · have H := atomIso_from_profile_eq B D A B' A' D' s hs hb hb' disj.symm disj' h
        (profile_eq_from_signature_eq h h' (by rwa [incidenceSignature_swap B A D]))
      obtain ⟨E⟩ := H
      exact .inr ⟨⟨E.blocks,E.second,E.first,
        fun i => by simpa only [neutralBlocks,union_comm] using E.neutral i,
        E.outsideSecond,E.outsideFirst⟩⟩
    · have H := atomIso_from_profile_eq B D A B' D' A' s hs hb hb' disj.symm disj'.symm h
        (profile_eq_from_signature_eq h h' (by rwa [incidenceSignature_swap B A D,
          incidenceSignature_swap B' A' D']))
      obtain ⟨E⟩ := H
      exact .inl ⟨⟨E.blocks,E.second,E.first,
        fun i => by simpa only [neutralBlocks,union_comm] using E.neutral i,
        E.outsideSecond,E.outsideFirst⟩⟩
  · intro hIso
    unfold BaseAtomIso at hIso
    rcases hIso with he | he <;> obtain ⟨e⟩ := he
    · exact e.signature_eq
    · simpa only [incidenceSignature_swap B' A' D'] using e.signature_eq

#print axioms signature_eq_iff_baseAtomIso
end XILONAI.FiniteTypeC
