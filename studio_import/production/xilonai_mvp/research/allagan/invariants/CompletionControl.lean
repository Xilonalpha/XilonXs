import TypeCShape

namespace XILONAI.Completions

def sixCycle (i : Fin 6) : Fin 6 := i + 1

def twoPlusFour (i : Fin 6) : Fin 6 :=
  ![1, 0, 3, 4, 5, 2] i

theorem sixCycle_no_two : ∀ i, sixCycle (sixCycle i) ≠ i := by decide
theorem twoPlusFour_at_zero : twoPlusFour (twoPlusFour 0) = 0 := by decide
theorem canonical_directions_not_conjugate :
    ¬ ∃ e : Fin 6 ≃ Fin 6, ∀ i, e (sixCycle i) = twoPlusFour (e i) := by
  rintro ⟨e,h⟩
  let i := e.symm 0
  have hi : e i = 0 := e.apply_symm_apply 0
  have Q : e (sixCycle (sixCycle i)) = e i := by
    rw [h (sixCycle i), h i, hi, twoPlusFour_at_zero]
  exact sixCycle_no_two i (e.injective Q)

#print axioms canonical_directions_not_conjugate
end XILONAI.Completions
