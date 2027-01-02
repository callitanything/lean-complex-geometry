module

public import ComplexGeometry.Surface.Blowup.Transform.CenterDivisor
import ComplexGeometry.Divisor.Component.NegativeRestriction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import ComplexGeometry.Surface.Blowup.Transform.TangentDivisor

/-!
# Degrees along a curve lifted to a point blow-up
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
  {ι : Type*} {L : LineCocycle E X ι} (s : L.sections) (hs : L.multiplicityAt s a ≠ ⊤)

theorem centerDivisor_degree :
    CurveDivisor.degree (centerDivisor e a hf hn) =
      (exceptionalLine e a).degreeOnCurve (contMDiff_curveLift e a hf hn) :=
  degree_zeroDivisor (centerSection_ne_zero e a hf hn)

theorem degreeOnCurve_curveLift (L : LineCocycle E X ι) :
    (L.pullback (contMDiff_blowdown e a)).degreeOnCurve (contMDiff_curveLift e a hf hn) =
      L.degreeOnCurve hf := by
  rw [degreeOnCurve, pullback_comp]
  have he : blowdown e a ∘ curveLift e a hf hn = f :=
    funext (blowdown_curveLift e a hf hn)
  exact congrArg degree (show L.pullback ((contMDiff_blowdown e a).comp
    (contMDiff_curveLift e a hf hn)) = L.pullback hf from by congr)

theorem degreeOnCurve_strictTransformLine :
    (strictTransformLine e a s).degreeOnCurve (contMDiff_curveLift e a hf hn) =
      L.degreeOnCurve hf - (L.multiplicityAt s a).toNat *
        CurveDivisor.degree (centerDivisor e a hf hn) := by
  rw [strictTransformLine,transformLine,degreeOnCurve_homLine,degreeOnCurve_power,
    degreeOnCurve_curveLift, centerDivisor_degree]

theorem degreeOnCurve_canonicalLine :
    (canonicalLine E (PointBlowup e a)).degreeOnCurve (contMDiff_curveLift e a hf hn) =
      (canonicalLine E X).degreeOnCurve hf + CurveDivisor.degree (centerDivisor e a hf hn) := by
  have he := ((canonicalIso e a).pullback (contMDiff_curveLift e a hf hn)).degree_eq
  change (canonicalLine E (PointBlowup e a) |>.pullback (contMDiff_curveLift e a hf hn)).degree = _
  rw [← he,← degreeOnCurve, degreeOnCurve_tensor,degreeOnCurve_curveLift,centerDivisor_degree]

end PointBlowup

end ComplexGeometry
