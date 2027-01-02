module

public import ComplexGeometry.Topology.Homology.Singular.SimplicialChains
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Real-valued cochains on integral singular chains
-/

public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory TauCeti AlgebraicTopology Module HomologicalComplex
open scoped MonoidalCategory TensorProduct

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- The change of cochain values sending the lifted integer one to $r$. -/
@[expose] def realCoefficient (r : ℝ) : integerCoefficients.{0} ⟶ ModuleCat.of ℤ ℝ :=
  (ULift.moduleEquiv (M := ℤ) (R := ℤ)).toModuleIso.hom ≫
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℝ r)

/-- The coefficient map sends an integer to its real multiple of the chosen weight. -/
theorem realCoefficient_apply (r : ℝ) (a : ULift.{0} ℤ) :
    realCoefficient r a = (a.down : ℝ) * r := by
  change a.down • r = (a.down : ℝ) * r
  rw [zsmul_eq_mul]

/-- Multiplication of real cochain values over the integers. -/
@[expose] def realMultiplication : ModuleCat.of ℤ ℝ ⊗ ModuleCat.of ℤ ℝ ⟶ ModuleCat.of ℤ ℝ :=
  ModuleCat.ofHom (LinearMap.mul' ℤ ℝ)

/-- Real multiplication sends a pure tensor to the product of its factors. -/
theorem realMultiplication_tmul (x y : ℝ) :
    realMultiplication (x ⊗ₜ[ℤ] y) = x * y := rfl

/-- The tensor of the two coefficient maps followed by multiplication has the product weight. -/
theorem realCoefficient_tensor (r s : ℝ) :
    (realCoefficient r ⊗ₘ realCoefficient s) ≫ realMultiplication =
      (ModuleCat.uliftTensorSelfIso ℤ).hom ≫ realCoefficient (r * s) := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
  rw [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ConcreteCategory.comp_apply, ModuleCat.uliftTensorSelfIso_hom_tmul,
    realMultiplication_tmul,realCoefficient_apply,realCoefficient_apply,realCoefficient_apply]
  change ((a.down : ℝ) * r) * (b.down * s) = ((a.down * b.down : ℤ) : ℝ) * (r * s)
  rw [Int.cast_mul]
  ac_rfl

variable (X : Type) [TopologicalSpace X]

/-- The coefficient homomorphism acts only on values. Both sides
use the same integral chains. -/
@[expose] def toRealValues (n : ℕ) (r : ℝ) :
    (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} n ⟶
      (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) n :=
  (TopCat.of X).singularCohomologyValueMap ℤ (realCoefficient r) n

/-- Changing coefficients commutes with Kronecker evaluation. -/
theorem kronecker_toRealValues (n : ℕ) (r : ℝ)
    (a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} n) :
    (TopCat.of X).singularKronecker ℤ n (toRealValues X n r a) =
      (TopCat.of X).singularKronecker ℤ n a ≫ realCoefficient r :=
  TopCat.singularKronecker_coefficient_naturality (TopCat.of X) ℤ (realCoefficient r) n a

end ComplexGeometry.Singular
