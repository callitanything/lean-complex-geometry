module

public import ComplexGeometry.Curve.Sphere.Residue.TopLogForm
import ComplexGeometry.Curve.Sphere.Residue.TopLogFormValue
public import ComplexGeometry.Curve.Residue.Trace.Value
public import ComplexGeometry.Curve.Sphere.Residue.DolbeaultClass

/-!
# Coordinate displays of the logarithmic density

A displayed logarithmic density in any linear model coordinates determines the same
typed form as the coordinate-free density for the same cutoff. This comparison uses
the point values at all finite points and at infinity.
-/

public noncomputable section

open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.FormComparison
open ComplexGeometry.ResidueTrace ComplexGeometry.LineCocycle ComplexGeometry.SerreDuality
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Function Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology Real

namespace ComplexGeometry.RiemannSphere

attribute [-instance] CommCStarAlgebra.toNormedCommRing
set_option maxRecDepth 2048
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A scalar form with the logarithmic density in the displayed affine chart and zero
at infinity gives the same typed form, in any linear coordinates. -/
theorem formEquiv_eq_topLogForm (e : ℂ ≃L[ℂ] (Fin 1 → ℂ))
    (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0)
    (τ : closedDolbeaultForms (trivialData ℂ RiemannSphere e) 1 1)
    (ha : ∀ (z : ℂ) (i : Fin 1), Form.point τ.val
      (ScalarForm.display (chartDisplay RiemannSphere e origin ⊤)) (↑z : RiemannSphere) i =
        (-((deriv χ (‖z‖ ^ 2) : ℝ) : ℂ) / (Complex.normSq (e 1 0) : ℂ)) •
          (Bidegree.basisGen .anti (0 : Fin 1) * OneVariable.dw))
    (hInf : ∀ (a : (trivialData ℂ RiemannSphere e).Display),
      infinity ∈ a.base → ∀ i, Form.point τ.val a infinity i = 0) :
    formEquiv e 1 1 τ.val = topLogForm χ hs h₀ h₁ :=
  topLogForm_unique χ hs h₀ h₁ _ (typedLogForm_value e τ χ ha) (typedLogForm_infinity e τ hInf)

end ComplexGeometry.RiemannSphere
