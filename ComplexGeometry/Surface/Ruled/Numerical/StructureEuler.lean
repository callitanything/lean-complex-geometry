module

import ComplexGeometry.Surface.Ruled.Numerical.PullbackCohomology
import ComplexGeometry.Surface.Classification.Table.RulingDimension
import ComplexGeometry.Surface.Ruled.Rational.FiberDegreeOne
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Curve.Degree.CurveEulerChar
import ComplexGeometry.Surface.Ruled.Rational.FiberNumbers

/-!
# The structure sheaf and degree-one lines on a ruling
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

theorem structureEulerChar_of_sphere (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) :
    structureEulerChar E X = 1 - (curveGenus B : ℤ) := by
  rw [← structureEulerChar_curve B,structureEulerChar,structureEulerChar,
    holomorphicEulerChar_def,holomorphicEulerChar_def]
  congr 1
  funext q
  rw [(h.spherePullbackCohomology d (trivial ℂ B) q).finrank_eq]
  rfl

theorem exists_line_of_sphere_degree_one
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (b : B) :
    ∃ A : LineCocycle E X X, ((line (point b)).pullback h.1).intersectionNumber d A = 1 := by
  obtain ⟨_,_,hf,hk⟩ := h.sphere_fiber_numbers d b
  exact exists_intersection_one_of_isotropic (h.algebraicDimension_eq_two_of_sphere d)
    (h.subsingleton_holomorphic_of_sphere d 2 le_rfl) hf hk

theorem euler_zero_of_sphere_degree_neg_one
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (b : B) {ι : Type*} (L : LineCocycle E X ι)
    (hd : ((line (point b)).pullback h.1).intersectionNumber d L = -1) : L.holomorphicEulerChar = 0 := by
  have hz (q : ℕ) : finrank ℂ (L.cohomology q) = 0 := by
    have := h.subsingleton_cohomology_of_sphere_degree_neg_one d b L hd q
    exact Module.finrank_zero_of_subsingleton
  simp [holomorphicEulerChar_def,hz]

end ComplexGeometry.IsHolomorphicFiberBundle
