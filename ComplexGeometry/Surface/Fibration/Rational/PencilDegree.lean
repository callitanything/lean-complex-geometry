module

import ComplexGeometry.LineBundle.Meromorphic.PencilLine
import ComplexGeometry.Curve.Sphere.LineBundle.Picard
import ComplexGeometry.Surface.Fibration.Intersection.BaseDegree
import ComplexGeometry.Curve.Degree.CurvePullbackDegree
public import ComplexGeometry.LineBundle.Meromorphic.PencilMap
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# The degree factor in the numerical class of a pencil
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module RiemannSphere CurveDivisor

open scoped RiemannSphere

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι}
  (s t : L.sections) (h : commonZeros s t = ∅)
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {r : B → RiemannSphere} (hr : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r) (he : r ∘ p = pencilMap s t h)
  (d : finrank ℂ E = 2)

include hp hr he

/-- Intersection with any line, with all multiplicities of the finite map
accounted for by its degree. -/
theorem intersectionNumber_pencil_factor (b : B) {κ : Type*} (A : LineCocycle E M κ) :
    A.intersectionNumber d L = (TauCeti.RiemannSurface.degree r : ℤ) *
      A.intersectionNumber d ((line (point b)).pullback hp) := by
  obtain ⟨e,_,_⟩ := existsUnique_pencilMap_iso s t h
  have hL : (hyperplane.pullback hr).pullback hp = hyperplane.pullback (contMDiff_pencilMap s t h) := by
    rw [pullback_comp]
    congr 1
  rw [e.intersectionNumber_right, ← hL, intersectionNumber_comm,
    intersectionNumber_pullback_of_degree hp b, degree_pullback, degree_hyperplane,
    mul_one, intersectionNumber_comm]

theorem intersectionNumber_pencil_factor_neg {κ : Type*} {A : LineCocycle E M κ}
    (hn : A.intersectionNumber d L < 0) (b : B) :
    A.intersectionNumber d ((line (point b)).pullback hp) < 0 := by
  rw [intersectionNumber_pencil_factor s t h hp hr he d b] at hn
  by_contra! hu
  exact hn.not_ge (mul_nonneg (Int.natCast_nonneg _) hu)

end ComplexGeometry.LineCocycle
