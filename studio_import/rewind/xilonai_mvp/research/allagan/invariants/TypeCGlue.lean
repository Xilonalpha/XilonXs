import TypeCBaseIso

namespace XILONAI.FiniteTypeC
open Finset XILONAI.LowCollision XILONAI.Transversals

variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq β]

inductive Tag (ι : Type*) where
  | left (i : ι) | right (i : ι) | neutral (i : ι) | extL | extR
  deriving DecidableEq

noncomputable def colorAtom (B : ι → Finset α) (A D : Finset α) : Tag ι → Finset α
  | .left i => B i ∩ A
  | .right i => B i ∩ D
  | .neutral i => neutralBlocks B A D i
  | .extL => exteriorPalette B A
  | .extR => exteriorPalette B D

def ActiveColor (B : ι → Finset α) (A D : Finset α) :=
  {x : α // (∃ i, x ∈ B i) ∨ x ∈ A ∨ x ∈ D}

omit [Fintype ι] [DecidableEq α] in
private theorem block_unique (B : ι → Finset α)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    {i j : ι} {x : α} (hi : x ∈ B i) (hj : x ∈ B j) : i=j := by
  by_contra e
  exact disjoint_left.mp (bd e) hi hj

omit [Fintype ι] in
private theorem colorTag_unique (B : ι → Finset α) (A D : Finset α)
    (bd : Pairwise fun i j => Disjoint (B i) (B j)) (ad : Disjoint A D)
    {t u : Tag ι} {x : α} (h : x ∈ colorAtom B A D t) (k : x ∈ colorAtom B A D u) :
    t = u := by
  have contraAD : ¬ (x ∈ A ∧ x ∈ D) := fun H => disjoint_left.mp ad H.1 H.2
  have same {i j : ι} : x ∈ B i → x ∈ B j → i=j := block_unique B bd
  cases t <;> cases u <;>
    simp only [colorAtom, mem_inter, neutralBlocks, mem_sdiff, mem_union, mem_exteriorPalette,
      Outside, not_or] at h k
  all_goals first
    | rfl
    | (congr 1; exact same h.1 k.1)
    | exact (contraAD ⟨h.2,k.2⟩).elim
    | exact (contraAD ⟨k.2,h.2⟩).elim
    | exact (contraAD ⟨h.1,k.1⟩).elim
    | exact (contraAD ⟨k.1,h.1⟩).elim
    | exact (k.2.1 h.2).elim
    | exact (k.2.2 h.2).elim
    | exact (h.2.1 k.2).elim
    | exact (h.2.2 k.2).elim
    | exact ((k.2 _) h.1).elim
    | exact ((h.2 _) k.1).elim

noncomputable def readColor (B : ι → Finset α) (A D : Finset α)
    (v : Σ t, colorAtom B A D t) : ActiveColor B A D :=
  ⟨v.2.val, by
    obtain ⟨t,x,h⟩ := v
    cases t <;>
      simp only [colorAtom,mem_inter,neutralBlocks,mem_sdiff,mem_exteriorPalette] at h
    · exact .inl ⟨_,h.1⟩
    · exact .inl ⟨_,h.1⟩
    · exact .inl ⟨_,h.1⟩
    · exact .inr (.inl h.1)
    · exact .inr (.inr h.1)⟩

theorem readColor_bijective (B : ι → Finset α) (A D : Finset α)
    (bd : Pairwise fun i j => Disjoint (B i) (B j)) (ad : Disjoint A D) :
    Function.Bijective (readColor B A D) := by
  classical
  constructor
  · rintro ⟨t,x,h⟩ ⟨u,y,k⟩ eq
    have e : x=y := congrArg Subtype.val eq
    subst y
    have ee := colorTag_unique B A D bd ad h k
    subst u
    rfl
  · rintro ⟨x,h⟩
    by_cases inB : ∃ i, x ∈ B i
    · obtain ⟨i,hi⟩ := inB
      by_cases ha : x ∈ A
      · exact ⟨⟨.left i,⟨x,mem_inter.mpr ⟨hi,ha⟩⟩⟩,rfl⟩
      by_cases hd : x ∈ D
      · exact ⟨⟨.right i,⟨x,mem_inter.mpr ⟨hi,hd⟩⟩⟩,rfl⟩
      exact ⟨⟨.neutral i,⟨x,mem_sdiff.mpr ⟨hi,fun hh => (mem_union.mp hh).elim ha hd⟩⟩⟩,rfl⟩
    · have out : Outside B x := fun i hi => inB ⟨i,hi⟩
      rcases h.resolve_left inB with ha | hd
      · exact ⟨⟨.extL,⟨x,(mem_exteriorPalette _ _ _).mpr ⟨ha,out⟩⟩⟩,rfl⟩
      · exact ⟨⟨.extR,⟨x,(mem_exteriorPalette _ _ _).mpr ⟨hd,out⟩⟩⟩,rfl⟩

def Tag.congr (e : ι ≃ κ) : Tag ι ≃ Tag κ where
  toFun := fun
    | .left i => .left (e i)
    | .right i => .right (e i)
    | .neutral i => .neutral (e i)
    | .extL => .extL
    | .extR => .extR
  invFun := fun
    | .left i => .left (e.symm i)
    | .right i => .right (e.symm i)
    | .neutral i => .neutral (e.symm i)
    | .extL => .extL
    | .extR => .extR
  left_inv t := by cases t <;> simp
  right_inv t := by cases t <;> simp
noncomputable def AtomIso.onPalette {B : ι → Finset α} {A D : Finset α}
    {B' : κ → Finset β} {A' D' : Finset β} (E : AtomIso B A D B' A' D')
    (bd : Pairwise fun i j => Disjoint (B i) (B j)) (ad : Disjoint A D)
    (bd' : Pairwise fun i j => Disjoint (B' i) (B' j)) (ad' : Disjoint A' D') :
    ActiveColor B A D ≃ ActiveColor B' A' D' :=
  (Equiv.ofBijective _ (readColor_bijective B A D bd ad)).symm.trans
    ((Equiv.sigmaCongr (Tag.congr E.blocks) (fun t =>
      match t with
      | .left i => E.first i
      | .right i => E.second i
      | .neutral i => E.neutral i
      | .extL => E.outsideFirst
      | .extR => E.outsideSecond)).trans
        (Equiv.ofBijective _ (readColor_bijective B' A' D' bd' ad')))


def Tag.block : Tag ι → Option ι
  | .left i | .right i | .neutral i => some i
  | _ => none

def Tag.inA : Tag ι → Bool
  | .left _ | .extL => true
  | _ => false

def Tag.inD : Tag ι → Bool
  | .right _ | .extR => true
  | _ => false

omit [Fintype ι] in
private theorem readColor_memberships (B : ι → Finset α) (A D : Finset α)
    (bd : Pairwise fun i j => Disjoint (B i) (B j)) (ad : Disjoint A D)
    (v : Σ t, colorAtom B A D t) :
    (∀ i, (readColor B A D v).val ∈ B i ↔ v.1.block = some i) ∧
    ((readColor B A D v).val ∈ A ↔ v.1.inA = true) ∧
    ((readColor B A D v).val ∈ D ↔ v.1.inD = true) := by
  obtain ⟨t,x,h⟩ := v
  have bi {j : ι} (hj : x ∈ B j) (i : ι) : x ∈ B i ↔ j=i :=
    ⟨block_unique B bd hj,fun e => e ▸ hj⟩
  have oppA (hd : x ∈ D) : x ∉ A := fun ha => disjoint_left.mp ad ha hd
  have oppD (ha : x ∈ A) : x ∉ D := fun hd => disjoint_left.mp ad ha hd
  cases t <;>
    simp only [colorAtom, mem_inter, neutralBlocks, mem_sdiff, mem_union, mem_exteriorPalette,
      Outside, not_or] at h <;>
    simp only [readColor,Tag.block,Tag.inA,Tag.inD,Option.some.injEq,reduceCtorEq]
  · exact ⟨bi h.1,by simp [h.2,oppD h.2]⟩
  · exact ⟨bi h.1,by simp [h.2,oppA h.2]⟩
  · exact ⟨bi h.1,by simp [h.2.1,h.2.2]⟩
  · exact ⟨by simpa using h.2,by simp [h.1,oppD h.1]⟩
  · exact ⟨by simpa using h.2,by simp [h.1,oppA h.1]⟩

theorem AtomIso.onPalette_preserves {B : ι → Finset α} {A D : Finset α}
    {B' : κ → Finset β} {A' D' : Finset β} (E : AtomIso B A D B' A' D')
    (bd : Pairwise fun i j => Disjoint (B i) (B j)) (ad : Disjoint A D)
    (bd' : Pairwise fun i j => Disjoint (B' i) (B' j)) (ad' : Disjoint A' D')
    (x : ActiveColor B A D) :
    let y := E.onPalette bd ad bd' ad' x
    (∀ i, x.val ∈ B i ↔ y.val ∈ B' (E.blocks i)) ∧
    (x.val ∈ A ↔ y.val ∈ A') ∧ (x.val ∈ D ↔ y.val ∈ D') := by
  obtain ⟨v,rfl⟩ := (readColor_bijective B A D bd ad).surjective x
  let f : (Σ t, ↥(colorAtom B A D t)) ≃ (Σ t, ↥(colorAtom B' A' D' t)) := Equiv.sigmaCongr (Tag.congr E.blocks) (fun t =>
    match t with
    | .left i => E.first i
    | .right i => E.second i
    | .neutral i => E.neutral i
    | .extL => E.outsideFirst
    | .extR => E.outsideSecond)
  have hy : E.onPalette bd ad bd' ad' (readColor B A D v) = readColor B' A' D' (f v) := by
    change readColor B' A' D' (f ((Equiv.ofBijective _ (readColor_bijective B A D bd ad)).symm
      ((Equiv.ofBijective _ (readColor_bijective B A D bd ad)) v))) = _
    rw [Equiv.symm_apply_apply]
  obtain ⟨hb,ha,hd⟩ := readColor_memberships B A D bd ad v
  obtain ⟨hb',ha',hd'⟩ := readColor_memberships B' A' D' bd' ad' (f v)
  have hf : (f v).1 = Tag.congr E.blocks v.1 := rfl
  dsimp only
  rw [hy]
  refine ⟨fun i => (hb i).trans (Iff.trans ?_ (hb' (E.blocks i)).symm),
    ha.trans (Iff.trans ?_ ha'.symm),hd.trans (Iff.trans ?_ hd'.symm)⟩
  · rw [hf]
    obtain ⟨t,w⟩ := v
    cases t <;> simp [Tag.congr,Tag.block]
  · rw [hf]
    obtain ⟨t,w⟩ := v
    cases t <;> simp [Tag.congr,Tag.inA]
  · rw [hf]
    obtain ⟨t,w⟩ := v
    cases t <;> simp [Tag.congr,Tag.inD]

#print axioms readColor_bijective
#print axioms AtomIso.onPalette_preserves
end XILONAI.FiniteTypeC
