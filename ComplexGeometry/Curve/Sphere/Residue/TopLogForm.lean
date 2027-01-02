module

public import ComplexGeometry.Curve.Residue.Trace.TopTrace
import ComplexGeometry.Curve.Sphere.Residue.TopLogFormValue
import ComplexGeometry.Manifold.Hermitian.DolbeaultCoordinates
public import ComplexGeometry.Curve.Sphere.Residue.LogClass
import ComplexGeometry.Curve.Sphere.Residue.DolbeaultClass
public import ComplexGeometry.Curve.Sphere.Residue.LogSection

/-!
# The logarithmic density on the Riemann sphere

For a cutoff $\chi$, the logarithmic density is a typed form of bidegree $(1,1)$.
Its class is the negative of the logarithmic class transported from the canonical line,
and its integral is $2\pi i$. The coordinate calculation is used internally.
-/

public noncomputable section

open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.FormComparison
open ComplexGeometry.LineCocycle ComplexGeometry.SerreDuality
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.Frame ANNS.ChapterIII.Bidegree.WithFrame
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.OneOne ComplexGeometry.ResidueTrace
open Function Filter Set TopologicalSpace CategoryTheory Opposite
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace ComplexGeometry.RiemannSphere

-- Use the same normed-field topology as the sphere charts.
attribute [-instance] CommCStarAlgebra.toNormedCommRing

set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def standardCoordinate : ℂ ≃L[ℂ] (Fin 1 → ℂ) :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm

private theorem curveTopClass_of_cycle
    (τ : closedDolbeaultForms (trivialData ℂ RiemannSphere standardCoordinate) 1 1) :
    curveTopCohomologyEquiv RiemannSphere 1 (typedDolbeaultClass ℂ RiemannSphere 1 1
      (toTopCycle ℂ RiemannSphere (Module.finrank_self ℂ)
        (formEquiv standardCoordinate 1 1 τ.val))) =
      canonicalDolbeaultEquiv ℂ RiemannSphere standardCoordinate 1 (dolbeaultClass τ) := by
  have hc := typedDolbeaultClass_eq_of_coordinates standardCoordinate
    (toTopCycle ℂ RiemannSphere (Module.finrank_self ℂ)
      (formEquiv standardCoordinate 1 1 τ.val)) τ rfl
  rw [hc, curveTopCohomologyEquiv_apply]
  change moduleCohomologyMap 1 (HolomorphicForm.topIso RiemannSphere
    (coordinateBasis standardCoordinate)).hom _ = _
  exact scalarDolbeaultEquiv_top ℂ RiemannSphere standardCoordinate 1 _

private theorem exists_typed_log (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0) :
    ∃ φ : typedForms ℂ RiemannSphere 1 1,
      (∀ z u v : ℂ, φ.val.val (↑z : RiemannSphere) ![u,v] =
        -((deriv χ (‖z‖ ^ 2) : ℝ) : ℂ) * (conj u * v - conj v * u)) ∧
      φ.val.val infinity = 0 ∧
      curveTopCohomologyEquiv RiemannSphere 1 (typedDolbeaultClass ℂ RiemannSphere 1 1
        (toTopCycle ℂ RiemannSphere (Module.finrank_self ℂ) φ)) = -sphereLogClass := by
  obtain ⟨τ, ha, hInf, _, hc⟩ := exists_logForm standardCoordinate χ hs h₀ h₁
  refine ⟨formEquiv standardCoordinate 1 1 τ.val, typedLogForm_value standardCoordinate τ χ ha,
    typedLogForm_infinity standardCoordinate τ hInf, ?_⟩
  rw [curveTopClass_of_cycle, hc]
  have h : standardCoordinate 1 0 = 1 := rfl
  rw [h, inv_one, one_smul]

/-- The typed logarithmic density associated with a cutoff equal to one near zero
and zero on $[1,\infty)$. -/
def topLogForm (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0) :
    typedForms ℂ RiemannSphere 1 1 := Classical.choose (exists_typed_log χ hs h₀ h₁)

/-- At a finite point the logarithmic density is $-\chi'(|z|^2)\,d\bar z\wedge dz$. -/
theorem topLogForm_apply (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0)
    (z u v : ℂ) :
    (topLogForm χ hs h₀ h₁).val.val (↑z : RiemannSphere) ![u,v] =
      -((deriv χ (‖z‖ ^ 2) : ℝ) : ℂ) * (conj u * v - conj v * u) :=
  (Classical.choose_spec (exists_typed_log χ hs h₀ h₁)).1 z u v

/-- The logarithmic density vanishes at infinity. -/
theorem topLogForm_infinity (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0) :
    (topLogForm χ hs h₀ h₁).val.val infinity = 0 :=
  (Classical.choose_spec (exists_typed_log χ hs h₀ h₁)).2.1

/-- The finite-point values and the value at infinity determine the logarithmic density. -/
theorem topLogForm_unique (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0)
    (φ : typedForms ℂ RiemannSphere 1 1)
    (ha : ∀ z u v : ℂ, φ.val.val (↑z : RiemannSphere) ![u,v] =
      -((deriv χ (‖z‖ ^ 2) : ℝ) : ℂ) * (conj u * v - conj v * u))
    (hInf : φ.val.val infinity = 0) : φ = topLogForm χ hs h₀ h₁ := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  induction x using OnePoint.rec with
  | infty => rw [hInf, topLogForm_infinity]
  | coe z =>
    apply ContinuousAlternatingMap.ext
    intro w
    have hw : ![w 0,w 1] = w := by
      funext i
      fin_cases i <;> rfl
    rw [← hw, ha, topLogForm_apply]

/-- The class of the logarithmic density maps to the negative of the logarithmic
principal-part class under evaluation of one-forms on $1$. -/
theorem topLogForm_class (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0) :
    curveTopCohomologyEquiv RiemannSphere 1 (typedDolbeaultClass ℂ RiemannSphere 1 1
      (toTopCycle ℂ RiemannSphere (Module.finrank_self ℂ) (topLogForm χ hs h₀ h₁))) =
        -sphereLogClass := (Classical.choose_spec (exists_typed_log χ hs h₀ h₁)).2.2

/-- The class is the negative of the logarithmic class transported to the
cohomology of holomorphic one-forms. -/
theorem topLogForm_class_eq (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0) :
    typedDolbeaultClass ℂ RiemannSphere 1 1
      (toTopCycle ℂ RiemannSphere (Module.finrank_self ℂ) (topLogForm χ hs h₀ h₁)) =
      -(curveTopCohomologyEquiv RiemannSphere 1).symm sphereLogClass := by
  apply (curveTopCohomologyEquiv RiemannSphere 1).injective
  rw [map_neg, LinearEquiv.apply_symm_apply, topLogForm_class]

/-- The logarithmic density has integral $2\pi i$. -/
theorem integralTopForm_topLogForm (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0) :
    integralTopForm ℂ RiemannSphere (Module.finrank_self ℂ) (topLogForm χ hs h₀ h₁) =
      2 * Real.pi * Complex.I := by
  have hv := topTrace_typedDolbeaultClass ℂ RiemannSphere (Module.finrank_self ℂ)
    (toTopCycle ℂ RiemannSphere (Module.finrank_self ℂ) (topLogForm χ hs h₀ h₁))
  rw [toTopCycle_apply] at hv
  rw [← hv, topTrace_eq_serreTrace, topLogForm_class]
  rw [map_neg, serreTrace_sphereLogClass]
  ring

end ComplexGeometry.RiemannSphere
