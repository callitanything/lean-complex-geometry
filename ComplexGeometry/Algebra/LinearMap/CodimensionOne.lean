module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# A pair criterion for codimension at most one
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem finrank_quotient_le_one_of_mem_combination (S : Submodule K V)
    (h : ∀ x y : V, ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y ∈ S) :
    finrank K (V ⧸ S) ≤ 1 := by
  by_contra! hdim
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (show 2 ≤ finrank K (V ⧸ S) from hdim)
  obtain ⟨x,hx⟩ := S.mkQ_surjective (v 0)
  obtain ⟨y,hy⟩ := S.mkQ_surjective (v 1)
  obtain ⟨a,b,hne,hm⟩ := h x y
  have hz : S.mkQ (a • x + b • y) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hm
  rw [map_add,map_smul,map_smul,hx,hy] at hz
  have he : ∑ i, ![a,b] i • v i = 0 := by simpa [Fin.sum_univ_two] using hz
  have hzero := Fintype.linearIndependent_iff.mp hv ![a,b] he
  exact hne.elim (fun ha ↦ ha (hzero 0)) (fun hb ↦ hb (hzero 1))

end ComplexGeometry
