module

public import ComplexGeometry.Topology.Cohomology.Real.Coefficients
public import ComplexGeometry.Topology.Cohomology.Linear.CupValues
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker

/-!
# Real-valued products of integral classes with arbitrary real weights
-/

public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory TauCeti AlgebraicTopology Module HomologicalComplex
open scoped MonoidalCategory TensorProduct

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable (X : Type) [TopologicalSpace X]

/-- The cup product of classes with real weights $r$ and $s$ has weight $rs$. -/
theorem cup_toRealValues (p q n : ℕ) (h : p + q = n)
    (a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} p)
    (b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} q)
    (r s : ℝ) :
    (TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv realMultiplication
      p q n h (toRealValues X p r a) (toRealValues X q s b) =
      toRealValues X n (r * s)
        ((TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
          (ModuleCat.uliftTensorSelfIso ℤ).hom p q n h a b) := by
  simp only [TauCeti.singularCup_def]
  exact cup_change_values (k := ℤ) ((TopCat.of X).alexanderWhitneyDiagonal
    (ModuleCat.uliftTensorSelfIso ℤ).inv) (ModuleCat.uliftTensorSelfIso ℤ).hom realMultiplication
    (realCoefficient r) (realCoefficient s) (realCoefficient (r * s))
    (realCoefficient_tensor r s) p q n h a b

end ComplexGeometry.Singular
