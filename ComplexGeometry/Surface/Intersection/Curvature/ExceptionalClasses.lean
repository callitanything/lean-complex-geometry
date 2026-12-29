module

public import ComplexGeometry.LineBundle.Curvature.Independence
public import ComplexGeometry.Surface.Blowup.Numerical.Intersection
public import ComplexGeometry.Surface.Blowup.DirectImage.Cohomology
public import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownLength
public import ComplexGeometry.Surface.Period.Pointwise.ExceptionalPairings
public import ComplexGeometry.Surface.Intersection.Curvature.Pairing
public import ComplexGeometry.Surface.Intersection.Positive.IntegralExpansion
public import ComplexGeometry.Curve.Sphere.LineBundle.Picard
public import ComplexGeometry.LineBundle.Pullback.Basic
public import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# Independence of the two exceptional curvature classes
-/

@[expose] public noncomputable section

open TopologicalSpace ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry.SurfaceAnalysis.Potentials
namespace ComplexGeometry.SurfaceAnalysis.Curvature
set_option maxHeartbeats 970000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "R" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℂ,E)
local notation "D" => 𝓘(ℝ,ℂ)
local notation "J" => 𝓘(ℂ)

open RiemannSphere PointBlowup LineCocycle
open scoped RiemannSphere

variable [T2Space M] (e : E ≃L[ℂ] ℂ × ℂ) (p : M)
  (q : PointBlowup e p)

abbrev firstMinus := ((exceptionalLine e p).power (-1)).pullback (contMDiff_blowdown e q)
abbrev secondMinus := (exceptionalLine e q).power (-1)

theorem exceptional_independent
    (hq : ∀ z, exceptional e p z ≠ q)
    (a : Weight (firstMinus e p q)) (b : Weight (secondMinus e p q)) :
    ∀ s t : ℝ, s ≠ 0 ∨ t ≠ 0 → ∀ u : PointBlowup e q → ℝ, ContMDiff R 𝓘(ℝ) ∞ u →
      s • a.form.val + t • b.form.val + (2 : ℝ) • ddbarForm E u ≠ 0 := by
  have hn : ∃ z, exceptional e p z ≠ q := ⟨infinity,hq _⟩
  apply independent a b (contMDiff_curveLift e q (contMDiff_exceptional e p) hn)
    (contMDiff_exceptional e q)
  · rw [firstMinus,degreeOnCurve_curveLift,degreeOnCurve_power,exceptionalLine_degree]
    norm_num
  · rw [secondMinus,degreeOnCurve_power]
    have ht : (centreLine e q (contMDiff_exceptional e p) hn).IsTrivial :=
      ⟨centreSection _ _ _ _,fun z ↦ mt (centreSection_eq_zero e q _ hn z).mp (hq z)⟩
    rw [degreeOnCurve, (RiemannSphere.isTrivial_iff_degree_eq_zero _).mp ht,mul_zero]
  · rw [secondMinus,degreeOnCurve_power,exceptionalLine_degree]
    norm_num
  · rw [firstMinus,degreeOnCurve_pullback]

end ComplexGeometry.SurfaceAnalysis.Curvature
