module

public import ComplexGeometry.Algebra.LinearMap.IntegralLattice
public import ComplexGeometry.Topology.Duality.FourManifold.HomologyPairing
public import ComplexGeometry.Manifold.Topology.ComplexEulerNumber
public import ComplexGeometry.Surface.Intersection.Euler.PoincareDuality

/-!
# The intersection pairing of a compact complex surface

Its radical is precisely the torsion subgroup. The induced form on the
free quotient is unimodular.
-/

@[expose] public noncomputable section

open Module Function Set TauCeti
open scoped Manifold ContDiff

namespace ComplexGeometry

open Singular

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] (h : finrank ℂ E = 2)

variable (X) in
def surfacePairing : LinearMap.BilinForm ℤ (IntegralHomology X 2) :=
  homologyIntersectionForm (complexFundamentalOrientation X (r := 1) h)
    (real_dimension_of_complex (r := 1) h)

theorem surfacePairing_symmetric : (surfacePairing X h).IsSymm :=
  homologyIntersectionForm_symmetric _ _

theorem surfacePairing_dual
    (a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2)
    (x : IntegralHomology X 2) :
    surfacePairing X h (surfaceDuality X h a) x =
      (((TopCat.of X).singularKronecker ℤ 2 a).hom x).down :=
  homologyIntersectionForm_dual _ _ _ _

theorem surfacePairing_surjective : Surjective (surfacePairing X h) :=
  surjective_homologyIntersectionForm _ _

omit [FiniteDimensional ℂ E] in
include E in
theorem finite_integralHomology_complex (n : ℕ) : Module.Finite ℤ (IntegralHomology X n) := by
  let := ComplexManifold.finiteCWType X 𝓘(ℂ,E) (n := ∞) (by simp)
  exact finite_singularHomology_of_finiteCWType X integerCoefficients.{0} n

theorem ker_surfacePairing :
    LinearMap.ker (surfacePairing X h) = Submodule.torsion ℤ (IntegralHomology X 2) := by
  let := finite_integralHomology_complex (E := E) (X := X) 2
  exact ker_pairing_eq_torsion _ (surfacePairing_symmetric h) (surfacePairing_surjective h)

theorem surfacePairing_unimodular : Bijective (pairingModTorsion (surfacePairing X h)) := by
  let := finite_integralHomology_complex (E := E) (X := X) 2
  exact pairingModTorsion_bijective _ (surfacePairing_symmetric h) (surfacePairing_surjective h)

end ComplexGeometry
