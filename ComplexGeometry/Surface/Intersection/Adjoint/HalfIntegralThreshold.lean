module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.SerreComparison
import ComplexGeometry.Surface.Fibration.Rational.FiberCriterion
import ComplexGeometry.Surface.Intersection.Adjoint.HalfIntegral
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The half-integral threshold and the rational fiber alternative
-/

@[expose] public noncomputable section

open Function Set ComplexGeometry Module ComplexGeometry.LineCocycle ComplexGeometry.CurveDivisor
open scoped ContDiff Manifold RiemannSphere
open ComplexGeometry.SurfaceAnalysis

namespace ComplexGeometry

set_option maxHeartbeats 1600000
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
  (hm : IsMinimalSurface E M) (ha : algebraicDimension E M = 2) (h : H.IsNefOnCurves d)
  (hp : 0 < H.intersectionNumber d H)
  (hk : (canonicalLine E M).intersectionNumber d H < 0)
  (hi : H.intersectionNumber d H * canonicalSquare M d <
    ((canonicalLine E M).intersectionNumber d H) ^ 2)

include hm ha h hp hk hi in
theorem LineCocycle.IsNefOnCurves.half_integral_threshold :
    (∃ (f : RiemannSphere → M) (hf : IsEmbeddedRationalCurve E f),
      HasNormalDegree E f 0 ∧ 0 < H.degreeOnCurve hf.holomorphic ∧
      IsGreatest {u : ℝ | ∀ (T : Set M) (A : IsAnalyticHypersurface E T),
        IsIrreducibleAnalyticSubset E T →
          0 ≤ (H.intersectionNumber d A.reducedLine : ℝ) +
            u * (canonicalLine E M).intersectionNumber d A.reducedLine}
        (H.degreeOnCurve hf.holomorphic / (2 : ℝ))) := by
  rcases h.half_integral_threshold_or_excess hm ha hp hk hi with hgood|⟨J,hbad⟩
  · exact hgood
  exact (hbad.ne' ((image_numbers d M).2.2 M J)).elim

include hm in
theorem SurfaceAnalysis.rational_fibers_or_proportional_curve
    (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
        (hs : Surjective p), IsProperMap p ∧ (∀ b, IsConnected (p ⁻¹' {b})) ∧
        (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ∧
        ∀ b, (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) = -2 ∧
          arithmeticGenus (fiberDivisorSection hp b) = 0 ∧
          fiberMultiplicity hp hs b = 1 ∧
          ∃ f : RiemannSphere → M, IsEmbeddedRationalCurve E f ∧
            range f = p ⁻¹' {b} ∧ HasNormalDegree E f 0) ∨
    (∃ (S : Set M) (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S ∧
      let H := C.reducedLine
      H.IsNefOnCurves d ∧ (canonicalLine E M).intersectionNumber d H < 0 ∧
      (0 < H.intersectionNumber d H ∧
      ∀ B : LineCocycle E M M, H.intersectionNumber d H *
        (canonicalLine E M).intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d H * H.intersectionNumber d B)) := by
  rcases rational_fibers_or_proportional_curve_or_excess hm hn with
    hgood | hprop | ⟨J,hbad⟩
  · exact Or.inl hgood
  · exact Or.inr hprop
  exact (hbad.ne' ((image_numbers d M).2.2 M J)).elim

end ComplexGeometry
