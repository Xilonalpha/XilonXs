import EqualityFilter

namespace XILONAI.FiniteTypeC
open Finset XILONAI.LowCollision XilonDispersed

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- Number of blocks incident with zero and with one center, respectively,
on the three decoded shapes (where every incidence has size at most one). -/
def incidenceSignature (B : ι → Finset α) (A D : Finset α) : ℕ × ℕ :=
  ( (univ.filter fun i => inc B A i + inc B D i = 0).card,
    (univ.filter fun i => inc B A i + inc B D i = 1).card )

theorem incidenceSignature_swap (B : ι → Finset α) (A D : Finset α) :
    incidenceSignature B D A = incidenceSignature B A D := by
  simp only [incidenceSignature, Nat.add_comm]

theorem signature_from_profile (B : ι → Finset α) (A D : Finset α)
    (h : blockProfile B A D ∈ attainingProfiles) :
    (blockProfile B A D = (0,0,[]) ∧ incidenceSignature B A D = (0,0)) ∨
    (blockProfile B A D = (1,0,[(0,1)]) ∧ incidenceSignature B A D = (0,1)) ∨
    (blockProfile B A D = (1,1,[(0,0)]) ∧ incidenceSignature B A D = (1,0)) := by
  classical
  simp only [attainingProfiles, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · refine Or.inl ⟨h,?_⟩
    have hr : sorted (irregularRows univ (inc B A) (inc B D)) = [] :=
      (show _ ∧ _ ∧ _ by simpa only [blockProfile, Prod.mk.injEq] using h : 
        extMass B A = 0 ∧ extMass B D = 0 ∧ sorted (irregularRows univ (inc B A) (inc B D)) = []).2.2
    have allTwo (i : ι) : inc B A i + inc B D i = 2 := by
      have q := profile_nil univ _ _ hr i (mem_univ i)
      simpa only using congrArg (fun p : ℕ × ℕ => p.1 + p.2) q
    simp [incidenceSignature, allTwo]
  · refine Or.inr (Or.inl ⟨h,?_⟩)
    have hr := (show extMass B A = 1 ∧ extMass B D = 0 ∧
        sorted (irregularRows univ (inc B A) (inc B D)) = [(0,1)] by
      simpa only [blockProfile, Prod.mk.injEq] using h).2.2
    obtain ⟨i,_,hi,rest⟩ := profile_one univ _ _ (0,1) hr
    have si : inc B A i + inc B D i = 1 := by simpa only using congrArg (fun p : ℕ × ℕ => p.1 + p.2) hi
    have sr (j : ι) (hj : j ≠ i) : inc B A j + inc B D j = 2 := by
      have q := rest j (mem_univ j) hj
      simpa only using congrArg (fun p : ℕ × ℕ => p.1 + p.2) q
    have z : univ.filter (fun j => inc B A j + inc B D j = 0) = ∅ := by
      ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty]; by_cases e : j = i
      · simp [e,si]
      · simp [sr j e]
    have o : univ.filter (fun j => inc B A j + inc B D j = 1) = {i} := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]; by_cases e : j = i
      · simp [e,si]
      · simp [e,sr j e]
    simp only [incidenceSignature,z,o,card_empty,card_singleton]
  · refine Or.inr (Or.inr ⟨h,?_⟩)
    have hr := (show extMass B A = 1 ∧ extMass B D = 1 ∧
        sorted (irregularRows univ (inc B A) (inc B D)) = [(0,0)] by
      simpa only [blockProfile, Prod.mk.injEq] using h).2.2
    obtain ⟨i,_,hi,rest⟩ := profile_one univ _ _ (0,0) hr
    have si : inc B A i + inc B D i = 0 := by simpa only using congrArg (fun p : ℕ × ℕ => p.1 + p.2) hi
    have sr (j : ι) (hj : j ≠ i) : inc B A j + inc B D j = 2 := by
      have q := rest j (mem_univ j) hj
      simpa only using congrArg (fun p : ℕ × ℕ => p.1 + p.2) q
    have z : univ.filter (fun j => inc B A j + inc B D j = 0) = {i} := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]; by_cases e : j = i
      · simp [e,si]
      · simp [e,sr j e]
    have o : univ.filter (fun j => inc B A j + inc B D j = 1) = ∅ := by
      ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty]; by_cases e : j = i
      · simp [e,si]
      · simp [sr j e]
    simp only [incidenceSignature,z,o,card_empty,card_singleton]

/-- Reindexing blocks without changing their two-center incidence counts
does not change the signature. -/
theorem incidenceSignature_reindex {κ β : Type*} [Fintype κ] [DecidableEq β]
    (B : ι → Finset α) (A D : Finset α) (B' : κ → Finset β) (A' D' : Finset β)
    (e : ι ≃ κ)
    (h : ∀ i, inc B A i + inc B D i = inc B' A' (e i) + inc B' D' (e i)) :
    incidenceSignature B A D = incidenceSignature B' A' D' := by
  have count (n : ℕ) :
      (univ.filter fun i => inc B A i + inc B D i = n).card =
      (univ.filter fun j => inc B' A' j + inc B' D' j = n).card := by
    have H : (univ.filter fun i => inc B A i + inc B D i = n).map e.toEmbedding =
        (univ.filter fun j => inc B' A' j + inc B' D' j = n) := by
      ext j
      simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨i,hi,rfl⟩
        rwa [← h i]
      · intro hj
        refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
        rwa [h (e.symm j), e.apply_symm_apply]
    rw [←H,card_map]
  exact Prod.ext (count 0) (count 1)

#print axioms signature_from_profile
#print axioms incidenceSignature_reindex
end XILONAI.FiniteTypeC
