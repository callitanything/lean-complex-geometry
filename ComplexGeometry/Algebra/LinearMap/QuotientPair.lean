module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# Realizing pair relations in a subspace of codimension at most one
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem exists_mem_combination_of_finrank_quotient_le_one
    (S : Submodule K V) [FiniteDimensional K (V ⧸ S)]
    (h : finrank K (V ⧸ S) ≤ 1) (x y : V) :
    ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y ∈ S := by
  have hn : ¬ LinearIndependent K ![S.mkQ x,S.mkQ y] := by
    intro hi
    have hc := hi.fintype_card_le_finrank
    rw [Fintype.card_fin] at hc
    omega
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨c 0,c 1,?_,?_⟩
  · fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQ (c 0 • x + c 1 • y) = 0
    rw [map_add,map_smul,map_smul]
    simpa [Fin.sum_univ_two] using hc

end ComplexGeometry
