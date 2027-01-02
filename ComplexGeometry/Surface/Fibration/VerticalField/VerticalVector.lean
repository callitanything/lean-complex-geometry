module

import ComplexGeometry.Surface.Fibration.VerticalField.SurfaceParameterChange
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Morphism.Basic
public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVector
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Manifold.Chart.ChartDifferential
import ComplexGeometry.Algebra.AlternatingForm.SurfaceVectorChange
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Vertical vectors from a relative canonical form in a chosen base frame
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [FiniteDimensional ℂ E] {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (e : E ≃ₗ[ℂ] ℂ × ℂ)

/-- Velocity in the preferred source chart, in frame `i` on the base.
This expression is used where the evaluation `U` does not vanish.
At its zeros one must use the holomorphic extension. -/
def verticalVector (i : κ) (y : X) : E :=
  (U.val y * R.factor (R.indexAt (p y)) i (p y))⁻¹ •
    surfaceVector e (modelDifferential E ℂ p y)

theorem modelDifferential_verticalVector (i : κ) (y : X) :
    modelDifferential E ℂ p y (verticalVector hp R U e i y) = 0 := by
  rw [verticalVector,map_smul,apply_surfaceVector,smul_zero]

variable {i j : κ} {x y : X} {b : B}

theorem verticalVector_ne_zero (hi : p y ∈ R.domain i)
    (hu : U.val y ≠ 0) (hy : Surjective (modelDifferential E ℂ p y)) :
    verticalVector hp R U e i y ≠ 0 := by
  rw [LinearMap.surjective_iff_ne_zero] at hy
  simp [verticalVector,smul_eq_zero,R.factor_ne_zero (R.mem_domain _) hi,hu,hy]

theorem verticalVector_change (hi : p y ∈ R.domain i) (hj : p y ∈ R.domain j) :
    verticalVector hp R U e j y =
      (R.factor i j (p y))⁻¹ • verticalVector hp R U e i y := by
  rw [verticalVector,verticalVector,R.comp _ i j _ (R.mem_domain _) hi hj,
    mul_left_comm,mul_inv,smul_smul]

theorem preferredToChart_verticalVector (i : κ)
    (hy : y ∈ (chartAt E x).source) (hz : p y ∈ (chartAt ℂ b).source) :
    preferredToChart hy (verticalVector hp R U e i y) =
      (((R.homLine (canonicalLine ℂ B)).pullback hp).homLine
        (canonicalLine E X) |>.coeff U.val ((i,b),x) y)⁻¹ •
          surfaceVector e (chartDifferential E ℂ (curveParameter b ∘ p) x y) := by
  rw [verticalVector,map_smul,surfaceVector_change,det_preferredToChart,
    chartDifferential_curveParameter_comp hp hy hz,map_smul,smul_smul,smul_smul]
  congr 1
  have hm : (transition E y x y)⁻¹ = transition E x y y :=
    (canonicalLine E X).factor_inv (i := y) (j := x) (mem_chart_source E y) hy
  have hn : (transition ℂ (p y) b (p y))⁻¹ = transition ℂ b (p y) (p y) :=
    (canonicalLine ℂ B).factor_inv (i := p y) (j := b) (mem_chart_source ℂ (p y)) hz
  change _ = (((R.factor (R.indexAt (p y)) i (p y) ^ (-1 : ℤ) *
    transition ℂ (p y) b (p y)) ^ (-1 : ℤ) * transition E y x y) * U.val y)⁻¹ * _
  simp only [zpow_neg,zpow_one,mul_inv,inv_inv,hm,hn]
  have ht := transition_ne_zero (mem_chart_source ℂ (p y)) hz
  rw [← hn]
  field_simp

end ComplexGeometry
