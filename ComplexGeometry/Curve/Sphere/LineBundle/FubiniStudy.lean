module

public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.LineBundle.Curvature.Positive
public import ComplexGeometry.Manifold.Hermitian.OfForm
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction

/-!
# The Fubini–Study metric on the Riemann sphere

The line bundle of degree one on the Riemann sphere has a metric with weight
`-log (1 + |z|²) / 2` in the affine coordinate `z`, and the same formula in the coordinate `1 / z`
at infinity. Its curvature form is `i dz ∧ dz̄ / (1 + |z|²)²`, which is positive. It is the
fundamental form of the Fubini–Study metric.
-/

public noncomputable section

open Complex Filter Set TopologicalSpace
open scoped ComplexConjugate ContDiff Manifold Topology TauCeti.ComplexManifold

namespace ComplexGeometry.RiemannSphere
open CurveDivisor SurfaceAnalysis.Curvature Function.locallyFinsuppWithin

/-- The function `-log (1 + |z|²) / 2`. -/
private def sphereWeight (z : ℂ) : ℝ := -(1 / 2) * Real.log (1 + ‖z‖ ^ 2)

private theorem one_add_pos (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by positivity

private theorem contDiff_sphereWeight : ContDiff ℝ ∞ sphereWeight :=
  contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).log fun z ↦ (one_add_pos z).ne')

private theorem sphereWeight_inv {w : ℂ} (hw : w ≠ 0) :
    sphereWeight w = sphereWeight w⁻¹ + Real.log ‖w⁻¹‖ := by
  have h₀ : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have h : 1 + ‖w⁻¹‖ ^ 2 = (1 + ‖w‖ ^ 2) * (‖w‖ ^ 2)⁻¹ := by
    rw [norm_inv]
    field_simp
    ring
  rw [sphereWeight, sphereWeight, h, Real.log_mul (one_add_pos w).ne' (inv_ne_zero (pow_ne_zero 2 h₀)),
    Real.log_inv, Real.log_pow, norm_inv, Real.log_inv]
  push_cast
  ring

private theorem fderiv_fderiv_sphereWeight (z : ℂ) (v w : ℂ) :
    fderiv ℝ (fderiv ℝ sphereWeight) z v w =
      -(inner ℝ v w / (1 + ‖z‖ ^ 2) - 2 * inner ℝ z v * inner ℝ z w / (1 + ‖z‖ ^ 2) ^ 2) := by
  have h₁ (y : ℂ) : HasFDerivAt (fun y : ℂ ↦ 1 + ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
    have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add (1 : ℝ)
    simpa [two_smul] using h
  have h₂ : fderiv ℝ sphereWeight = fun y ↦ (-(1 + ‖y‖ ^ 2)⁻¹) • innerSL ℝ y := by
    funext y
    have h := ((h₁ y).log (one_add_pos y).ne').const_mul (-(1 / 2) : ℝ)
    refine h.fderiv.trans ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring
  have h₃ : HasFDerivAt (fun y : ℂ ↦ -(1 + ‖y‖ ^ 2)⁻¹)
      (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ • (2 : ℝ) • innerSL ℝ z) z := by
    have h := ((hasDerivAt_inv (one_add_pos z).ne').comp_hasFDerivAt z (h₁ z)).neg
    refine h.congr_fderiv ?_
    rw [← neg_smul, neg_neg]
  have h₄ := h₃.smul (innerSL ℝ (E := ℂ)).hasFDerivAt
  rw [h₂]
  refine (congrArg (fun T ↦ T v w) h₄.fderiv).trans ?_
  change -(1 + ‖z‖ ^ 2)⁻¹ * inner ℝ v w +
    (((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (2 * inner ℝ z v)) * inner ℝ z w = _
  ring

private theorem im_leviForm_sphereWeight (z v w : ℂ) :
    (TauCeti.leviForm sphereWeight z v w).im = -((conj v * w).im / (2 * (1 + ‖z‖ ^ 2) ^ 2)) := by
  have h := (one_add_pos z).ne'
  rw [TauCeti.im_leviForm_apply, fderiv_fderiv_sphereWeight, fderiv_fderiv_sphereWeight]
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  rw [hz] at h ⊢
  simp only [Complex.inner, smul_eq_mul, mul_re, mul_im, conj_re, conj_im, I_re, I_im]
  field_simp
  ring

/-- The metric on the line bundle of degree one. In the frame of an index `a` its weight is
`-log (1 + |z|²) / 2` for the preferred coordinate `z` at `a`. -/
def hyperplaneWeight : Weight hyperplane where
  u a x := -(1 / 2) * Real.log (1 + ‖chartAt ℂ a x‖ ^ 2)
  smooth a x hx := by
    have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (chartAt ℂ a) x :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a) hx.1
    exact contDiff_sphereWeight.contDiffAt.contMDiffAt.comp x (contMDiffAt_real h)
  glue a b x ha hb := by
    change sphereWeight (chartAt ℂ a x) = sphereWeight (chartAt ℂ b x) + Real.log ‖hyperplane.factor a b x‖
    by_cases hab : a = b
    · subst b
      rw [hyperplane.self a x ha, norm_one, Real.log_one, add_zero]
    -- two different frames overlap only in the affine part
    have hx : x ≠ infinity := by
      rintro rfl
      induction a using OnePoint.rec with
      | infty =>
        induction b using OnePoint.rec with
        | infty => exact hab rfl
        | coe b => exact (by simpa [affine] using hb.1 : False)
      | coe a => exact (by simpa [affine] using ha.1 : False)
    induction x using OnePoint.rec with
    | infty => exact (hx rfl).elim
    | coe z =>
      induction a using OnePoint.rec with
      | infty =>
        induction b using OnePoint.rec with
        | infty => exact (hab rfl).elim
        | coe b =>
          have hz : z ≠ 0 := by simpa using ha.1
          have hf : hyperplane.factor infinity ↑b ↑z = z := by
            change CurveDivisor.factor infinityDivisor _ _ _ = _
            simp [CurveDivisor.factor, equation, infinityDivisor, single_apply, curveParameter]
          have h := sphereWeight_inv (inv_ne_zero hz)
          rw [inv_inv] at h
          rw [hf, chartAt_infinity, chartAt_coe, atInfinity_coe, affine_coe]
          exact h
      | coe a =>
        induction b using OnePoint.rec with
        | infty =>
          have hz : z ≠ 0 := by simpa using hb.1
          have hf : hyperplane.factor ↑a infinity ↑z = z⁻¹ := by
            change CurveDivisor.factor infinityDivisor _ _ _ = _
            simp [CurveDivisor.factor, equation, infinityDivisor, single_apply, curveParameter]
          rw [hf, chartAt_infinity, chartAt_coe, atInfinity_coe, affine_coe]
          exact sphereWeight_inv hz
        | coe b =>
          have hf : hyperplane.factor ↑a ↑b ↑z = 1 := by
            change CurveDivisor.factor infinityDivisor _ _ _ = _
            simp [CurveDivisor.factor, equation, infinityDivisor, single_apply]
          rw [hf, chartAt_coe, chartAt_coe, norm_one, Real.log_one, add_zero]

/-- The weight in the frame of an index `a`, for the preferred coordinate at `a`. -/
theorem hyperplaneWeight_u (a x : RiemannSphere) :
    hyperplaneWeight.u a x = -(1 / 2) * Real.log (1 + ‖chartAt ℂ a x‖ ^ 2) := by
  rw [hyperplaneWeight]

/-- **The Fubini–Study form.** In the preferred coordinate `z` at a point the curvature form of
`hyperplaneWeight` is `i dz ∧ dz̄ / (1 + |z|²)²`. Its value on tangent vectors `v` and `w` is
`2 Im (v̄ w) / (1 + |z|²)²`. As for every curvature form here there is no factor `1 / (2π)`. -/
theorem hyperplaneWeight_form_apply (x : RiemannSphere) (v w : ℂ) :
    hyperplaneWeight.form.val x ![v, w] =
      2 * (conj v * w).im / (1 + ‖chartAt ℂ x x‖ ^ 2) ^ 2 := by
  have hx : x ∈ hyperplane.domain x := hyperplane.mem_domain x
  have hu := (hyperplaneWeight.smooth x x hx).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  have h₀ := (one_add_pos (chartAt ℂ x x)).ne'
  have h : TauCeti.manifoldLeviForm ℂ (hyperplaneWeight.u x) x =
      TauCeti.leviForm sphereWeight (chartAt ℂ x x) := by
    rw [TauCeti.manifoldLeviForm_def]
    refine TauCeti.leviForm_congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)] with z hz
    change sphereWeight (chartAt ℂ x ((chartAt ℂ x).symm z)) = _
    rw [(chartAt ℂ x).right_inv hz]
  rw [hyperplaneWeight.form_apply hx, smul_apply,
    TauCeti.ddbarForm_apply_of_contMDiffAt hu, h, im_leviForm_sphereWeight, smul_eq_mul]
  field_simp

/-- The metric on the line bundle of degree one is positive. -/
theorem isPositive_hyperplaneWeight : hyperplaneWeight.IsPositive := by
  intro x v hv
  have h : (conj v * (I * v)).im = ‖v‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp
  rw [smul_eq_mul, hyperplaneWeight_form_apply, h]
  have := one_add_pos (chartAt ℂ x x)
  have := norm_pos_iff.mpr hv
  positivity

/-- **The Fubini–Study metric on the Riemann sphere**, normalized so that its fundamental form is the
curvature form of `hyperplaneWeight`. -/
def fubiniStudyMetric : HermitianMetric ℂ RiemannSphere :=
  HermitianMetric.ofForm hyperplaneWeight.form (fun x v w ↦ hyperplaneWeight.invariant x v w)
    isPositive_hyperplaneWeight

/-- The fundamental form of the Fubini–Study metric is the curvature form of the metric on the line
bundle of degree one. -/
theorem fundamentalForm_fubiniStudyMetric :
    fubiniStudyMetric.fundamentalForm = hyperplaneWeight.form :=
  HermitianMetric.fundamentalForm_ofForm _ _ _

/-- The Fubini–Study metric is Kähler. -/
theorem isKahler_fubiniStudyMetric : fubiniStudyMetric.IsKahler := by
  rw [HermitianMetric.IsKahler, fundamentalForm_fubiniStudyMetric]
  exact Subtype.ext ((TauCeti.mextDerivₗ_apply _ _ _).trans
    ((TauCeti.mem_closedForms _ _).mp hyperplaneWeight.closed))

/-- In the preferred coordinate `z` at a point the Fubini–Study metric is `2 Re (v̄ w) / (1 + |z|²)²`,
which is half the metric of the unit sphere under stereographic projection. -/
theorem fubiniStudyMetric_inner (x : RiemannSphere) (v w : ℂ) :
    fubiniStudyMetric.inner x v w = 2 * (conj v * w).re / (1 + ‖chartAt ℂ x x‖ ^ 2) ^ 2 := by
  refine (HermitianMetric.ofForm_inner _ _ _ x v w).trans ?_
  rw [smul_eq_mul, hyperplaneWeight_form_apply]
  simp

end ComplexGeometry.RiemannSphere
