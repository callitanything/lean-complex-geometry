module

import ComplexGeometry.Surface.Fibration.Intersection.BaseDegree
import ComplexGeometry.Surface.Ruled.FiberLine
import ComplexGeometry.Curve.Sphere.LineBundle.Picard
public import ComplexGeometry.Fibration.DirectImage.TrivialRegularFiber
public import ComplexGeometry.Manifold.FiberBundle.BundleSubmersion
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Fibration.RegularFiber.RegularFiberDivisor
import ComplexGeometry.Surface.Ruled.BundleCriterion

/-!
# Degree on an arbitrary fiber of a holomorphic projective line bundle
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

omit [Nontrivial B] [ConnectedSpace X] in
/-- The fiber class can be taken at any base point. The map from the
sphere parametrizes the fiber over a possibly different point. -/
theorem degree_sphere_fiber (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) (d : finrank ℂ E = 2)
    (b c : B) {i : RiemannSphere → X} (hi : IsEmbeddedRationalCurve E i)
    (he : range i = p ⁻¹' {c}) {ι : Type*} (L : LineCocycle E X ι) :
    (L.pullback hi.holomorphic).degree = ((line (point b)).pullback h.1).intersectionNumber d L := by
  have hs : IsDefiningSection (fiberDivisorSection h.1 c) (range i) := by
    rw [he]
    exact isDefiningSection_fiberDivisorSection h.1 c (fun x _ ↦ h.surjective_mfderiv x)
  have hd := intersectionNumber_eq_degreeOnCurve d L hi.holomorphic hi.embedding hi.immersion hs
  rw [← degreeOnCurve,← hd,intersectionNumber_comm,intersectionNumber_pullback_of_degree h.1 b,
    (isPointSection c).degree_eq_one,one_mul]

omit [Nontrivial B] [ConnectedSpace X] in
theorem isTrivialOnRegularFiber_of_sphere_degree_zero
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) (d : finrank ℂ E = 2) (b : B)
    {ι : Type*} {L : LineCocycle E X ι} (hz : ((line (point b)).pullback h.1).intersectionNumber d L = 0)
    (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B) :
    L.IsTrivialOnRegularFiber e h.1 c (fun x _ ↦ h.surjective_mfderiv x) := by
  obtain ⟨i,hi,he⟩ := h.rational_fibers c
  apply isTrivialOnRegularFiber_of_parametrization h.1 e _ hi he
  exact (RiemannSphere.isTrivial_iff_degree_eq_zero _).mpr
    ((h.degree_sphere_fiber d b c hi he L).trans hz)

end ComplexGeometry.IsHolomorphicFiberBundle
