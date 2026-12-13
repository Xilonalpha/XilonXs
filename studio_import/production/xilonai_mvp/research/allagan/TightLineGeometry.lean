import ProfileSaturation

namespace XILONAI.CompletionSaturation
open Finset XILONAI.Transversals
open scoped BigOperators

/-- Abstract form of the zero-weight obstruction in the pendent family.
The normal positive targets have a unique line, and the zero-weight
cover constraint forces direction i at a point with two D markers. -/
theorem pendent_normal_direction_forced
    {ι α : Type*} [DecidableEq ι] (i : ι) (mark : ι → α)
    (direction : (ι → α) → ι) (P : (ι → α) → Prop)
    (lineUnique : ∀ x y, P x → P y →
      (∀ j, j ≠ direction x → y j = x j) → direction y = direction x)
    (fixedMarker : ∀ x, P x → ∃ k, k ≠ i ∧ k ≠ direction x ∧ x k = mark k)
    (closedUpdate : ∀ x, P x → direction x ≠ i →
      P (Function.update x (direction x) (mark (direction x))))
    (zeroCover : ∀ y, P y → (∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      y j = mark j ∧ y k = mark k) → direction y=i) :
    ∀ x, P x → direction x=i := by
  intro x hx
  by_contra hn
  let j := direction x
  let y := Function.update x j (mark j)
  obtain ⟨k,hki,hkj,hk⟩ := fixedMarker x hx
  have Py : P y := closedUpdate x hx hn
  have H : direction y = j := lineUnique x y hx Py (fun l hl => by
    exact Function.update_of_ne hl (mark j) x)
  have Z : direction y = i := zeroCover y Py
    ⟨j,k,hn,hki,Ne.symm hkj,by simp [y],by exact (Function.update_of_ne (show k ≠ j from hkj) (mark j) x).trans hk⟩
  exact hn (H.symm.trans Z)

/-- In an isolated-family optimal cover, a saturated two-exterior
right necessarily omits the isolated block and one ordinary block,
whenever its two-exterior extension count reaches the dual quota. -/
theorem e2_two_exterior_omits_pivot
    {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Fintype ι]
    (B : ι → Finset α) (A D R : Finset α)
    (i : ι) (a d : α)
    (bd : Pairwise fun j k => Disjoint (B j) (B k)) (hAD : Disjoint A D)
    (hR : R.card = Fintype.card ι) (hs : 6 ≤ Fintype.card ι)
    (eA : exteriorPalette B A = {a}) (eD : exteriorPalette B D = {d})
    (haR : a ∈ R) (hdR : d ∈ R)
    (hQ : ∀ j, j ≠ i → (neutralBlocks B A D j).card ≤ Fintype.card ι-2)
    (quota : Fintype.card ι * (Fintype.card ι - 2) ≤
      (extensions (twoExternal B A D) R).card) :
    ∃ k, k ≠ i ∧ Disjoint R (B i) ∧ Disjoint R (B k) := by
  classical
  let n := Fintype.card ι
  let q := n-2
  let S := extensions (twoExternal B A D) R
  change n*q ≤ S.card at quota
  have hn : 0 < n := by omega
  have hq : 0 < q := by omega
  have Hqn : q<n := by omega
  obtain ⟨haA,hao⟩ := (mem_exteriorPalette B A a).mp (by simp [eA])
  obtain ⟨hdD,hdo⟩ := (mem_exteriorPalette B D d).mp (by simp [eD])
  have had : a ≠ d := fun h => disjoint_left.mp hAD haA (h.symm ▸ hdD)
  have geo (T : Finset α) (ht : T ∈ S) : R ⊆ T ∧ Regular B A D T := by
    obtain ⟨ht2,inc⟩ := (mem_extensions _ R T).mp ht
    exact ⟨inc,two_geometry B A D T bd hAD ht2⟩
  have SN : S.Nonempty := card_pos.mp ((Nat.mul_pos hn hq).trans_le quota)
  obtain ⟨T,ht⟩ := SN
  obtain ⟨j,k,hjk,hj,hk⟩ := two_omitted B A D R T bd hR (geo T ht).1 (geo T ht).2
    haR hdR hao hdo had
  have bound := two_exterior_card B A D R S bd hAD j k hjk hj hk hR haR hdR haA hdD hao hdo geo
  by_cases e : j=i
  · subst j
    exact ⟨k,Ne.symm hjk,hj,hk⟩
  by_cases f : k=i
  · subst k
    exact ⟨j,hjk,hk,hj⟩
  have upper : S.card ≤ q*q := bound.trans (Nat.mul_le_mul (hQ j e) (hQ k f))
  exact ((Nat.not_lt_of_ge (quota.trans upper))
    (Nat.mul_lt_mul_of_pos_right Hqn hq)).elim

#print axioms pendent_normal_direction_forced
#print axioms e2_two_exterior_omits_pivot
end XILONAI.CompletionSaturation
