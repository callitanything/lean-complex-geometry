module

import ComplexGeometry.Algebra.Character.CharacterRank
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Defs

/-!
# Ranks of character spaces including the infinite case
-/

public section

open Module TensorProduct Cardinal

namespace ComplexGeometry

variable (A : Type*) [AddCommGroup A]

/-- Extension of scalars to the rationals preserves the integral rank. -/
theorem rank_rat_tensor_eq_int :
    Module.rank ℚ (ℚ ⊗[ℤ] A) = Module.rank ℤ A := by
  exact (TensorProduct.isBaseChange ℤ A ℚ).rank_eq

/-- Real characters determine the integral rank with all infinite
cardinals identified with infinity. -/
theorem toENat_rank_real_characters_eq_int :
    Cardinal.toENat (Module.rank ℝ (A →+ ℝ)) = Cardinal.toENat (Module.rank ℤ A) := by
  have he : Module.rank ℝ (A →+ ℝ) = Module.rank ℝ (Module.Dual ℝ (ℝ ⊗[ℤ] A)) :=
    (realCharacterDual A).rank_eq
  have hb : Module.rank ℝ (ℝ ⊗[ℤ] A) = Module.rank ℤ A :=
    (TensorProduct.isBaseChange ℤ A ℝ).rank_eq
  rw [he, ← hb]
  by_cases hfinite : Module.Finite ℝ (ℝ ⊗[ℤ] A)
  · let : Module.Finite ℝ (ℝ ⊗[ℤ] A) := hfinite
    simpa using congrArg Cardinal.toENat (Module.dual_rank_eq (K := ℝ) (V := ℝ ⊗[ℤ] A))
  · have hdual : ¬ Module.Finite ℝ (Module.Dual ℝ (ℝ ⊗[ℤ] A)) := by
      intro h
      exact hfinite ((Module.finite_dual_iff ℝ).mp h)
    apply Eq.trans (Cardinal.toENat_eq_top.mpr ?_) (Cardinal.toENat_eq_top.mpr ?_).symm
    · exact not_lt.mp (mt Module.rank_lt_aleph0_iff.mp hdual)
    · exact not_lt.mp (mt Module.rank_lt_aleph0_iff.mp hfinite)

end ComplexGeometry
