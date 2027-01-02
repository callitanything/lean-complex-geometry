module

public import ComplexGeometry.Surface.Blowup.Transform.CenterDivisor
import ComplexGeometry.AnalyticSet.Meridian.Local.TransverseParameter
import ComplexGeometry.Divisor.Multiplicity.CurveMultiplicity
import ComplexGeometry.Divisor.Multiplicity.MultiplicityPullback
import ComplexGeometry.Surface.Blowup.Transform.TransformOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# The contact formula on all branches of a parametrized curve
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
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [PreconnectedSpace B] {f : B → X} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ f)
  (hn : ∃ y, f y ≠ a)
  {ι : Type*} {L : LineCocycle E X ι} (s : L.sections) (hs : L.multiplicityAt s a ≠ ⊤)

theorem vanishingOrder_strictTransform (b : B) :
    (L.pullback hf).vanishingOrder (L.pullbackSections hf s) b =
      ((strictTransformLine e a s).pullback (contMDiff_curveLift e a hf hn)).vanishingOrder
        ((strictTransformLine e a s).pullbackSections (contMDiff_curveLift e a hf hn)
          (strictTransform e a s hs)) b +
      L.multiplicityAt s a *
        (centerLine e a hf hn).vanishingOrder (centerSection e a hf hn) b := by
  obtain ⟨c,h0,hc,he⟩ := exists_curveParameter_inverse b
  have hr := ramificationIndexAt_eq_one_of_leftInverse hc
    (show ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (curveParameter b) (c 0) by
      rw [h0]; exact contMDiffAt_curveParameter b) he
  have ho := orderAlong_strictTransform e a s hs
    ((contMDiff_curveLift e a hf hn _).comp 0 hc)
  have hcomp : blowdown e a ∘ (curveLift e a hf hn ∘ c) = f ∘ c :=
    funext fun z ↦ blowdown_curveLift e a hf hn (c z)
  rw [hcomp,← orderAlong_pullback hf s c,
    ← orderAlong_pullback (contMDiff_curveLift e a hf hn) (strictTransform e a s hs) c,
    ← orderAlong_pullback (contMDiff_curveLift e a hf hn) (exceptionalSection e a) c] at ho
  simp only [orderAlong_curve _ hc,hr,mul_one,h0] at ho
  exact ho

end PointBlowup

end ComplexGeometry
