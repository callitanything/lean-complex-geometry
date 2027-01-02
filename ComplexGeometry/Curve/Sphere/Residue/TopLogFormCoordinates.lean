module

public import ComplexGeometry.Curve.Sphere.Residue.TopLogForm
import ComplexGeometry.Curve.Residue.PlaneIntegral
import ComplexGeometry.Curve.Residue.Trace.Residue
import ComplexGeometry.Curve.Sphere.Residue.LogSection

/-!
# The logarithmic density in arbitrary coordinates

The image of the typed logarithmic density in the canonical line depends on the
chosen linear coordinate. The underlying typed form and its integral do not.
-/

public noncomputable section

open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.FormComparison
open ComplexGeometry.LineCocycle ComplexGeometry.SerreDuality
open Function Filter Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff Topology Real

namespace ComplexGeometry.RiemannSphere

attribute [-instance] CommCStarAlgebra.toNormedCommRing
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- In any linear coordinate the class of the typed logarithmic density maps to
$-e(1)_0^{-1}$ times the logarithmic class of the canonical line. -/
theorem topLogForm_class_coordinates (e : ℂ ≃L[ℂ] (Fin 1 → ℂ))
    (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0) :
    moduleCohomologyMap 1 (HolomorphicForm.topIso RiemannSphere (coordinateBasis e)).hom
      (typedDolbeaultClass ℂ RiemannSphere 1 1
        (toTopCycle ℂ RiemannSphere (Module.finrank_self ℂ) (topLogForm χ hs h₀ h₁))) =
      -((e 1 0)⁻¹ • sphereLogClass) := by
  let ξ := moduleCohomologyMap 1 (HolomorphicForm.topIso RiemannSphere (coordinateBasis e)).hom
    (typedDolbeaultClass ℂ RiemannSphere 1 1
      (toTopCycle ℂ RiemannSphere (Module.finrank_self ℂ) (topLogForm χ hs h₀ h₁)))
  have hd : Module.finrank_self ℂ = e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ) :=
    Subsingleton.elim _ _
  have ht := topTrace_typedDolbeaultClass ℂ RiemannSphere (Module.finrank_self ℂ)
    (toTopCycle ℂ RiemannSphere (Module.finrank_self ℂ) (topLogForm χ hs h₀ h₁))
  rw [toTopCycle_apply, integralTopForm_topLogForm, hd, topTrace_eq_canonicalTrace ℂ RiemannSphere e] at ht
  change canonicalTrace ℂ RiemannSphere e ξ = 2 * Real.pi * Complex.I at ht
  have hp : (2 * Real.pi * Complex.I * e 1 0 : ℂ) ≠ 0 :=
    mul_ne_zero Complex.two_pi_I_ne_zero (PlaneResidue.apply_one_ne_zero e)
  rw [canonicalTrace_eq_serreTrace (M := RiemannSphere) e, LinearMap.smul_apply, smul_eq_mul] at ht
  have he : e 1 0 ≠ 0 := PlaneResidue.apply_one_ne_zero e
  have ht' : -(2 * Real.pi * Complex.I * e 1 0) * serreTrace RiemannSphere ξ =
      2 * Real.pi * Complex.I * e 1 0 * (e 1 0)⁻¹ := by
    calc
      _ = 2 * Real.pi * Complex.I := ht
      _ = 2 * Real.pi * Complex.I * e 1 0 * (e 1 0)⁻¹ := by field_simp
  have hξ : serreTrace RiemannSphere ξ = -(e 1 0)⁻¹ := by
    apply mul_left_cancel₀ hp
    linear_combination -ht'
  change ξ = _
  rw [eq_smul_sphereLogClass ξ, hξ, neg_smul]

end ComplexGeometry.RiemannSphere
