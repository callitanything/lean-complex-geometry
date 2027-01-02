module

import ComplexGeometry.Surface.Ruled.Numerical.FiberPullback
import ComplexGeometry.Algebra.LinearMap.IsotropicPairingRank
import ComplexGeometry.Surface.Ruled.Numerical.StructureEuler
import ComplexGeometry.Surface.Intersection.RankOne.Homology
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Surface.Ruled.Numerical.PullbackCohomology
import ComplexGeometry.Surface.Ruled.Rational.FiberNumbers
import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure

/-!
# The second Betti number of a holomorphic projective line bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsHolomorphicFiberBundle

open Module LineCocycle CurveDivisor

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}

/-- Fiber and relative degree-one classes detect every integral homology
class modulo torsion. The calculation applies to nonminimal rulings too. -/
theorem secondBettiNumber_eq_two_of_sphere
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) (d : finrank ℂ E = 2) :
    bettiNumber X 2 = 2 := by
  let := finite_integralHomology_complex (E := E) (X := X) 2
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  let F := ((line (point b)).pullback h.1)
  have hf : F.intersectionNumber d F = 0 := (h.sphere_fiber_numbers d b).2.2.1
  obtain ⟨A,ha⟩ := h.exists_line_of_sphere_degree_one d b
  let D := surfaceIntegralDuality X d
  let Q := surfacePairing X d
  have hs := surjective_surfaceIntegralDuality_firstChern d
    (h.subsingleton_holomorphic_of_sphere d 2 le_rfl)
  have hz (x : IntegralHomology X 2) (hx : Q (D F.firstChern) x = 0)
      (hy : Q (D A.firstChern) x = 0) (y : IntegralHomology X 2) : Q x y = 0 := by
    obtain ⟨L,rfl⟩ := hs x
    obtain ⟨P,rfl⟩ := hs y
    have hx' : F.intersectionNumber d L = 0 := (intersectionNumber_eq_surfacePairing d F L).trans hx
    have hy' : A.intersectionNumber d L = 0 := (intersectionNumber_eq_surfacePairing d A L).trans hy
    exact (intersectionNumber_eq_surfacePairing d L P).symm.trans
      (h.intersection_zero_of_sphere_and_degree_one d b ha hx' hy' P)
  rw [intersectionNumber_eq_surfacePairing] at hf ha
  have hr := finrank_eq_two_of_isotropic_pair (surfacePairing_symmetric d)
    (surfacePairing_surjective d) hf ha hz
  rw [bettiNumber,← finrank_eq_rank,hr]
  simp

end ComplexGeometry.IsHolomorphicFiberBundle
