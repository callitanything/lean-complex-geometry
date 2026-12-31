module

public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
public import TauCeti.AlgebraicTopology.Cohomology.Cap.RestrictScalars

/-!
# Integral homology classes with real coefficients

The map sends the integer one to the real number one, in every degree.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology
open scoped MonoidalCategory

namespace ComplexGeometry.Singular

variable {X : Type} [TopologicalSpace X]

/-- The unit of the real coefficients, as a map from the lifted integers. -/
abbrev realUnit : integerCoefficients.{0} ⟶
    (ModuleCat.restrictScalars (Int.castRingHom ℝ)).obj (𝟙_ (ModuleCat.{0} ℝ)) :=
  ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℝ)

theorem realUnit_one : realUnit (ULift.up 1) = (1 : ℝ) :=
  (ModuleCat.uliftUnitToRestrictScalars_apply (Int.castRingHom ℝ) ⟨1⟩).trans
    (map_one (Int.castRingHom ℝ))

variable (X) in
/-- Integral classes with real coefficients, by the inclusion of coefficients. -/
def realHomologyMap (n : ℕ) :
    IntegralHomology X n →+ (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
      (ModuleCat.of ℝ ℝ)).obj (TopCat.of X)) :=
  ((TopCat.of X).restrictScalarsHomologyMap (Int.castRingHom ℝ) realUnit n).hom.toAddMonoidHom

end ComplexGeometry.Singular
