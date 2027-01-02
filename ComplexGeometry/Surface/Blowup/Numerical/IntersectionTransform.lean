module

import ComplexGeometry.Surface.Blowup.Transform.SmoothTransform
public import ComplexGeometry.Surface.Blowup.Transform.TransformRegularity
public import ComplexGeometry.Surface.Blowup.Transform.CenterDivisor
import ComplexGeometry.Divisor.Multiplicity.MultiplicityOne
import ComplexGeometry.Surface.Blowup.Numerical.LiftDegrees
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import ComplexGeometry.Divisor.Component.NegativeRestriction
import ComplexGeometry.Curve.RiemannRoch.EffectiveDegree

/-!
# The intersection formula for a smooth divisor and a parametrized curve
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

open Classical in
theorem intersectionWith_curveLift :
    (smooth_strictTransform e a D).intersectionWith (contMDiff_curveLift e a hf hn) =
      D.intersectionWith hf -
        if a ∈ S then CurveDivisor.degree (centerDivisor e a hf hn) else 0 := by
  let s := D.canonicalSection
  have hS : IsDefiningSection s S := D.isDefiningSection
  have hs := (lt_of_le_of_lt (multiplicityAt_le_one_of_defining e a s hS)
    (by simp : (1 : ℕ∞) < ⊤)).ne
  rw [(smooth_strictTransform e a D).intersectionWith_eq _
    (isDefiningSection_strictTransform e a s hs hS),
    D.intersectionWith_eq _ hS,degreeOnCurve_strictTransformLine]
  split
  · rename_i h
    have hz := (hS.zero_iff a).mpr h
    simp [(multiplicityAt_eq_one_iff e.toLinearEquiv hz).mpr (hS.transverse a hz)]
  · rename_i h
    simp [(multiplicityAt_eq_zero s a).mpr ((hS.zero_iff a).not.mpr h)]

open Classical in
include he hd in
theorem intersectionWith_strictTransform :
    (smooth_strictTransform e a D).intersectionWith (contMDiff_curveLift e a hf hn) =
      D.intersectionWith hf - if a ∈ S ∩ range f then 1 else 0 := by
  rw [intersectionWith_curveLift e a hf hn D,centerDivisor_degree_of_embedding e a hf hn he hd]
  by_cases h : a ∈ S <;> simp [h]

end PointBlowup

end ComplexGeometry
