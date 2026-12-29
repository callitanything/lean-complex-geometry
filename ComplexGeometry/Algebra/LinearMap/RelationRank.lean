module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Independent relations in a finite family
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype I]

theorem exists_independent_relations (v : I → V) {n : ℕ}
    (h : finrank K V + n ≤ Fintype.card I) :
    ∃ w : Fin n → I → K, LinearIndependent K w ∧ ∀ j, (∑ i, w j i • v i) = 0 := by
  let T := Fintype.linearCombination K v
  have hker : n ≤ finrank K (LinearMap.ker T) := by
    have he := T.finrank_range_add_finrank_ker
    rw [finrank_fintype_fun_eq_card] at he
    have hl := (LinearMap.range T).finrank_le
    omega
  obtain ⟨u,hu⟩ := exists_linearIndependent_of_le_finrank hker
  refine ⟨_,hu.map' (LinearMap.ker T).subtype (Submodule.ker_subtype _),fun j ↦ ?_⟩
  exact (Fintype.linearCombination_apply K v (u j).val).symm.trans (u j).property

end ComplexGeometry
