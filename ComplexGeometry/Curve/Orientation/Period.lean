module

public import ComplexGeometry.Manifold.OneForm.Cohomology.RealDeRhamClass
import ComplexGeometry.Curve.Chern.PointChernEvaluation
import ComplexGeometry.Curve.Orientation.PointPeriod
import ComplexGeometry.Manifold.OneForm.Cohomology.TopIntegral
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
public import ComplexGeometry.Curve.Orientation.RealOrientation
public import ComplexGeometry.Manifold.OneForm.Cohomology.DeRhamPeriods
public import ComplexGeometry.Topology.Orientation.Curve.CurveFundamentalClass

/-!
# The orientation of the fundamental class of a curve

The period of a closed two-form on the fundamental class is its integral for the complex
orientation. In particular a form that is positive for this orientation has positive period.
-/

public noncomputable section

open Function IsManifold Set
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace ComplexGeometry

open CurveOrientation Singular TauCeti

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]

/-- A closed two-form with integral zero on a compact connected curve is exact. -/
theorem deRhamClass_eq_zero_of_integral_eq_zero (σ : closedForms 𝓘(ℝ,ℂ) B 2)
    (h : integralTopForm (realOrientation B) σ.val.val = 0) :
    deRhamCohomology.mk 𝓘(ℝ,ℂ) 2 σ = 0 :=
  topClass_eq_zero_of_integral_eq_zero _ σ h

/-- The class of a closed two-form is determined by its integral. -/
theorem deRhamClass_eq_integral_smul {σ τ : closedForms 𝓘(ℝ,ℂ) B 2}
    (h : integralTopForm (realOrientation B) τ.val.val = 1) :
    deRhamCohomology.mk 𝓘(ℝ,ℂ) 2 σ =
      integralTopForm (realOrientation B) σ.val.val • deRhamCohomology.mk 𝓘(ℝ,ℂ) 2 τ :=
  topClass_eq_integral_smul _ h

/-- **The orientation of the fundamental class.** On a compact connected Hausdorff curve, the period
of a closed real two-form on `curveFundamentalClass B` is its integral for the complex
orientation. -/
theorem deRhamPeriod_curveFundamentalClass (σ : closedForms 𝓘(ℝ,ℂ) B 2) :
    deRhamPeriodEquiv ℂ B 2 (realDeRhamClass ℂ B 2 σ) (curveFundamentalClass B) =
      integralTopForm (realOrientation B) σ.val.val := by
  change deRhamPeriodEquiv ℂ B 2 (deRhamCohomology.mk 𝓘(ℝ, ℂ) 2 σ)
    (curveFundamentalClass B) = _
  obtain ⟨c⟩ := nonempty_coordinateRadius (Classical.arbitrary B)
  have h := c.period_pointForm (curveFundamentalClass B)
  rw [LineCocycle.chernPeriods_curveFundamentalClass, LineCocycle.degree_divisor,
    CurveDivisor.degree_point, Int.cast_one] at h
  rw [deRhamClass_eq_integral_smul c.integral_pointForm, map_smul]
  exact (congrArg (integralTopForm (realOrientation B) σ.val.val * ·) h).trans (mul_one _)

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B] in
/-- The value of a two-form on a pair of tangent vectors is a determinant. -/
theorem apply_eq_mul_det (φ : RoughForm 𝓘(ℝ,ℂ) B ℝ 2) (x : B) (w : Fin 2 → ℂ) :
    φ x w = φ x ![(1 : ℂ), Complex.I] * Complex.basisOneI.det w := by
  have h := congrArg (fun q : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ ↦ q w)
    (AlternatingMap.eq_smul_basis_det Complex.basisOneI (φ x).toAlternatingMap)
  refine h.trans ?_
  change φ x Complex.basisOneI * _ = _
  rw [Complex.coe_basisOneI]
  rfl

/-- A closed two-form that is nonnegative on each pair `v, iv` and positive on one of them
has positive period on the fundamental class. -/
theorem deRhamPeriod_curveFundamentalClass_pos (σ : closedForms 𝓘(ℝ,ℂ) B 2)
    (h : ∀ x (v : ℂ), 0 ≤ σ.val.val x ![v, Complex.I * v])
    (hp : ∃ x, ∃ v : ℂ, 0 < σ.val.val x ![v, Complex.I * v]) :
    0 < deRhamPeriodEquiv ℂ B 2 (deRhamCohomology.mk 𝓘(ℝ,ℂ) 2 σ) (curveFundamentalClass B) := by
  have h1 (x : B) : 0 ≤ σ.val.val x ![(1 : ℂ), Complex.I] := by
    simpa only [mul_one] using h x 1
  change 0 < deRhamPeriodEquiv ℂ B 2 (realDeRhamClass ℂ B 2 σ) (curveFundamentalClass B)
  rw [deRhamPeriod_curveFundamentalClass]
  refine integralTopForm_pos _ (σ.val.isSmoothForm.of_le (by simp))
    (isClosed_tsupport _).isCompact (fun x b hb ↦ ?_) ?_
  · rw [orientationAt_realOrientation] at hb
    have hd : 0 < Complex.basisOneI.det b :=
      (Module.Basis.orientation_eq_iff_det_pos Complex.basisOneI b).mp hb.symm
    exact (apply_eq_mul_det σ.val.val x b).symm ▸ mul_nonneg (h1 x) hd.le
  · obtain ⟨x, v, hv⟩ := hp
    refine ⟨x, Complex.basisOneI, (orientationAt_realOrientation x).symm, ?_⟩
    change 0 < σ.val.val x Complex.basisOneI
    rw [Complex.coe_basisOneI]
    refine (h1 x).lt_of_ne fun h0 ↦ hv.ne' ?_
    refine (apply_eq_mul_det σ.val.val x _).trans ?_
    rw [← h0, zero_mul]

end ComplexGeometry
