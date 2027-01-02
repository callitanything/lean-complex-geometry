module

import ComplexGeometry.Surface.Blowup.Numerical.IntersectionTransform
import ComplexGeometry.Surface.Intersection.Pairing.IntersectionDivisor
public import ComplexGeometry.Surface.Blowup.Transform.CenterDivisor
import ComplexGeometry.Surface.Blowup.Transform.SmoothTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Separation of two curves by a single point blow-up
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
  {S : Set X} (D : IsSmoothHypersurface ℂ E S)

omit [CompactSpace B] [T2Space B] in
include hf hn D in
theorem not_subset_strictTransformSet (h : ¬ range f ⊆ S) :
    ¬ range (curveLift e a hf hn) ⊆ strictTransformSet e a S := by
  intro hsub
  apply h
  rintro _ ⟨b,rfl⟩
  have hy := image_mono (f := blowdown e a) hsub
  rw [image_strictTransformSet] at hy
  apply closure_minimal sdiff_subset D.closed
  exact hy ⟨_,mem_range_self b,blowdown_curveLift e a hf hn b⟩

open Classical in
theorem disjoint_curveLift_iff (h : ¬ range f ⊆ S) :
    Disjoint (strictTransformSet e a S) (range (curveLift e a hf hn)) ↔
      D.intersectionWith hf =
        if a ∈ S then CurveDivisor.degree (centerDivisor e a hf hn) else 0 := by
  rw [← (smooth_strictTransform e a D).intersectionWith_eq_zero_iff (contMDiff_curveLift e a hf hn) (not_subset_strictTransformSet e a hf hn D h),
    intersectionWith_curveLift e a hf hn D,sub_eq_zero]

include he hd hn in
theorem disjoint_strictTransformSet_iff (h : ¬ range f ⊆ S) (ha : a ∈ S ∩ range f) :
    Disjoint (strictTransformSet e a S) (strictTransformSet e a (range f)) ↔
      D.intersectionWith hf = 1 := by
  rw [← range_curveLift e a hf hn,disjoint_curveLift_iff e a hf hn D h,ite_eq_left ha.1,
    centerDivisor_degree_of_embedding e a hf hn he hd,ite_eq_left ha.2]

end PointBlowup

end ComplexGeometry
