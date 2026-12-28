module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Integral rank and real additive characters
-/

public section

open Module TensorProduct

namespace ComplexGeometry

variable (A : Type*) [AddCommGroup A]

/-- Tensoring an abelian group with the rationals preserves the integral
rank, even if the abelian group has torsion. -/
theorem finrank_rat_tensor_eq_int : finrank ℚ (ℚ ⊗[ℤ] A) = finrank ℤ A := by
  exact (TensorProduct.isBaseChange ℤ A ℚ).finrank_eq

/-- An additive real character extends uniquely to a linear functional on
the real scalar extension. -/
@[expose] noncomputable def realCharacterDual :
    (A →+ ℝ) ≃ₗ[ℝ] Module.Dual ℝ (ℝ ⊗[ℤ] A) := by
  let e : (A →+ ℝ) ≃ₗ[ℝ] (A →ₗ[ℤ] ℝ) := {
    toFun := AddMonoidHom.toIntLinearMap
    invFun := LinearMap.toAddMonoidHom
    left_inv f := by ext x; rfl
    right_inv f := by ext x; rfl
    map_add' f g := by ext x; rfl
    map_smul' c f := by ext x; rfl
  }
  let e' : (A →ₗ[ℤ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ (ℝ ⊗[ℤ] A) :=
    LinearMap.liftBaseChangeEquiv ℝ
  exact e.trans e'

/-- The dimension of real additive characters computes the same finite
rank, with the zero convention for infinite rank on both sides. -/
theorem finrank_real_characters_eq_int : finrank ℝ (A →+ ℝ) = finrank ℤ A := by
  calc
    finrank ℝ (A →+ ℝ) = finrank ℝ (Module.Dual ℝ (ℝ ⊗[ℤ] A)) :=
      (realCharacterDual A).finrank_eq
    _ = finrank ℝ (ℝ ⊗[ℤ] A) := Subspace.dual_finrank_eq
    _ = finrank ℤ A := (TensorProduct.isBaseChange ℤ A ℝ).finrank_eq

end ComplexGeometry
