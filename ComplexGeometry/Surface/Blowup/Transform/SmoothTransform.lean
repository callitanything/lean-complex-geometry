module

import ComplexGeometry.Surface.Blowup.Lift.LiftImmersion
import ComplexGeometry.Surface.Blowup.Numerical.LiftDegrees
public import ComplexGeometry.Surface.Blowup.Transform.CenterDivisor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import ComplexGeometry.Curve.RiemannRoch.EffectiveDegree

/-!
# The strict transform of an embedded compact curve and its square
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [ConnectedSpace B] [T2Space B] {f : B → X} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ f)
  (hn : ∃ y, f y ≠ a)
  (he : Topology.IsEmbedding f) (hd : ∀ b, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) f b))

omit [T2Space B] in
include hf hn he hd in
theorem isSmoothHypersurface_curveLift :
    IsSmoothHypersurface ℂ E (range (curveLift e a hf hn)) :=
  isSmoothHypersurface_of_closedEmbedding e.toLinearEquiv (contMDiff_curveLift e a hf hn)
    ((contMDiff_curveLift e a hf hn).continuous.isClosedEmbedding
      (isEmbedding_curveLift e a hf hn he).injective)
    (fun b ↦ injective_mfderiv_curveLift e a hf hn (hd b))

omit [T2Space B] in
include hf hn he hd in
theorem isSmoothHypersurface_strictTransformSet :
    IsSmoothHypersurface ℂ E (strictTransformSet e a (range f)) := by
  rw [← range_curveLift e a hf hn]
  exact isSmoothHypersurface_curveLift e a hf hn he hd

open Classical in
include he hd in
theorem centerDivisor_degree_of_embedding :
    CurveDivisor.degree (centerDivisor e a hf hn) = if a ∈ range f then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨b,hb⟩ := h
    rw [centerDivisor_eq_point e a hf hn he.injective hb (hd b),CurveDivisor.degree_point]
  · rename_i h
    rw [centerDivisor_eq_zero e a hf hn h,map_zero]

open Classical in
include he hd in
theorem selfIntersection_curveLift (D : IsSmoothHypersurface ℂ E (range f)) :
    (isSmoothHypersurface_curveLift e a hf hn he hd).selfIntersection
      (contMDiff_curveLift e a hf hn) =
      D.selfIntersection hf - if a ∈ range f then 1 else 0 := by
  have h := (isSmoothHypersurface_curveLift e a hf hn he hd).adjunction_degree
    (contMDiff_curveLift e a hf hn)
    (fun b ↦ injective_mfderiv_curveLift e a hf hn (hd b))
  rw [degreeOnCurve_canonicalLine,centerDivisor_degree_of_embedding e a hf hn he hd] at h
  have hD := D.adjunction_degree hf hd
  omega

end PointBlowup

end ComplexGeometry
