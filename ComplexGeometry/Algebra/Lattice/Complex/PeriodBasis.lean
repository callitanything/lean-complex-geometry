module

import ComplexGeometry.Algebra.LinearMap.PeriodCoordinates
public import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Full real bases of period columns
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {ι J V : Type} [Fintype ι] [Fintype J] [AddCommGroup V] [Module ℂ V]

/-- When there are twice as many independent real periods as complex
dimensions, a complex basis gives relations whose columns form a real basis. -/
theorem exists_basis_of_period_relations (v : ι → V)
    (hv : ∀ a : ι → ℝ, (∑ i, (a i : ℂ) • v i) = 0 → ∀ i, a i = 0)
    (c : Basis J ℂ V) (hi : Fintype.card ι = 2 * Fintype.card J) :
    ∃ b : Basis ι ℝ (J → ℂ), ∀ j, (∑ i, b i j • v i) = 0 := by
  have := Module.Finite.of_basis c
  have hr : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr hv
  have hd : Fintype.card ι = finrank ℝ V := by
    rw [finrank_real_of_complex, finrank_eq_card_basis c, hi]
  let a := basisOfLinearIndependentOfCardEqFinrank' v hr hd
  have hj : Fintype.card ι = finrank ℝ (J → ℂ) := by
    rw [finrank_real_of_complex, finrank_fintype_fun_eq_card, hi]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' (periodCoordinates a c)
    (linearIndependent_periodCoordinates a c) hj,fun j ↦ ?_⟩
  have ha : ⇑a = v := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  simpa only [coe_basisOfLinearIndependentOfCardEqFinrank', ha] using
    sum_periodCoordinates_smul a c j

variable [DecidableEq ι]

/-- The integer combinations of the columns, used as transition values. -/
def periodColumns (b : Basis ι ℝ (J → ℂ)) : (ι → ℤ) →ₗ[ℤ] (J → ℂ) :=
  (Pi.basisFun ℤ ι).constr ℤ b

omit [Fintype J] in
@[simp]
theorem periodColumns_single (b : Basis ι ℝ (J → ℂ)) (i : ι) :
    periodColumns b (Pi.single i 1) = b i := by
  simpa only [periodColumns, Pi.basisFun_apply] using (Pi.basisFun ℤ ι).constr_basis ℤ b i

omit [Fintype J] [DecidableEq ι] in
theorem periodColumns_mem (b : Basis ι ℝ (J → ℂ)) (a : ι → ℤ) :
    periodColumns b a ∈ Submodule.span ℤ (range b) := by
  rw [periodColumns, Basis.constr_apply_fintype]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self i))

end ComplexGeometry
