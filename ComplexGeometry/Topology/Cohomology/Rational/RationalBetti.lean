module

public import ComplexGeometry.Topology.Betti.Basic
public import TauCeti.AlgebraicTopology.Singular.Coefficients.FlatBaseChange

/-!
# Comparing integral ranks with rational Betti numbers

The integral homology used here has lifted coefficients. Changing these
to the integers precedes flat base change. Finiteness is needed only
for the formula with a natural number on the right.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology TensorProduct
open scoped ENat

namespace ComplexGeometry

variable (X : Type) [TopologicalSpace X] (n : ℕ)

/-- Rational singular homology in the same universe as the coefficients. -/
abbrev RationalHomology : Type :=
  ((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)

def rationalHomologyEquiv : (ℚ ⊗[ℤ] IntegralHomology X n) ≃ₗ[ℚ] RationalHomology X n := by
  let e : IntegralHomology X n ≃ₗ[ℤ] ((TauCeti.singularChains ℤ).obj (TopCat.of X)).homology n :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app (TopCat.of X)).toLinearEquiv
  letI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  exact (e.baseChange ℤ ℚ).trans (TauCeti.singularHomologyTensorIso ℤ ℚ (TopCat.of X) n).toLinearEquiv

theorem bettiNumber_eq_rank_rational :
    bettiNumber X n = Cardinal.toENat (Module.rank ℚ (RationalHomology X n)) := by
  rw [bettiNumber_eq_rank_rat_tensor]
  exact congrArg Cardinal.toENat (rationalHomologyEquiv X n).rank_eq

theorem bettiNumber_eq_finrank_rational [FiniteDimensional ℚ (RationalHomology X n)] :
    bettiNumber X n = (Module.finrank ℚ (RationalHomology X n) : ℕ∞) := by
  rw [bettiNumber_eq_rank_rational, ← Module.finrank_eq_rank, map_natCast]

end ComplexGeometry
