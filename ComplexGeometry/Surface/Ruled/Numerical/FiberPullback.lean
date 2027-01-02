module

import ComplexGeometry.Surface.Ruled.Numerical.FiberDegree
import ComplexGeometry.Fibration.DirectImage.SmoothTrivialPullback
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Manifold.FiberBundle.BundleSection
import ComplexGeometry.Surface.Fibration.Intersection.BaseDegree

/-!
# Descent of any line bundle of fiber degree zero along a ruling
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
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {p : X → B}

theorem exists_pullback_of_sphere_degree_zero
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (b : B) {ι : Type*} {L : LineCocycle E X ι}
    (hz : ((line (point b)).pullback h.1).intersectionNumber d L = 0) :
    ∃ D : LineCocycle ℂ B B, Nonempty ((D.pullback h.1).Iso L) := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  have hc (c : B) : IsConnected (p ⁻¹' {c}) := by
    obtain ⟨x,hx⟩ := h.2.1 c
    exact ⟨⟨x,hx⟩,h.isPreconnected_fiber _⟩
  exact exists_iso_pullback_of_trivialOnFibers e h.1 h.1.continuous.isProperMap
    h.surjective_mfderiv hc (h.isTrivialOnRegularFiber_of_sphere_degree_zero d b hz e)

theorem self_zero_of_sphere_degree_zero
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (b : B) {ι : Type*} {L : LineCocycle E X ι}
    (hz : ((line (point b)).pullback h.1).intersectionNumber d L = 0) :
    L.intersectionNumber d L = 0 := by
  obtain ⟨D,⟨u⟩⟩ := h.exists_pullback_of_sphere_degree_zero d b hz
  rw [← u.intersectionNumber_left d L,intersectionNumber_pullback_of_degree h.1 b,hz,mul_zero]

/-- The intersection functionals of a fiber and of any line of fiber
degree one detect numerical triviality. -/
theorem intersection_zero_of_sphere_and_degree_one
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (b : B) {κ : Type*} {A : LineCocycle E X κ}
    (ha : ((line (point b)).pullback h.1).intersectionNumber d A = 1)
    {ι : Type*} {L : LineCocycle E X ι}
    (hz : ((line (point b)).pullback h.1).intersectionNumber d L = 0) (h₀ : A.intersectionNumber d L = 0)
    {μ : Type*} (P : LineCocycle E X μ) :
    L.intersectionNumber d P = 0 := by
  obtain ⟨D,⟨u⟩⟩ := h.exists_pullback_of_sphere_degree_zero d b hz
  rw [intersectionNumber_comm,← u.intersectionNumber_left d A,
    intersectionNumber_pullback_of_degree h.1 b,ha,mul_one] at h₀
  rw [← u.intersectionNumber_left d P,intersectionNumber_pullback_of_degree h.1 b,h₀,zero_mul]

end ComplexGeometry.IsHolomorphicFiberBundle
