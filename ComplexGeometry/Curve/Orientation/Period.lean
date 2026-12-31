module

public import ComplexGeometry.Curve.Chern.PointChernEvaluation
public import ComplexGeometry.Curve.Orientation.PointPeriod
public import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity

/-!
# The orientation of the fundamental class of a curve

The period of a closed two-form on the fundamental class is its integral for the complex
orientation. In particular a form that is positive for this orientation has positive period.
-/

@[expose] public noncomputable section

open Function IsManifold Set
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace ComplexGeometry

open CurveOrientation Singular TauCeti

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]

/-- A closed two-form with integral zero on a compact connected curve is exact. -/
theorem deRhamClass_eq_zero_of_integral_eq_zero (σ : closedForms 𝓘(ℝ,ℂ) B 2)
    (h : integralTopForm (realOrientation B) σ.val.val = 0) :
    deRhamCohomology.mk 𝓘(ℝ,ℂ) 2 σ = 0 := by
  let τ : compactlySupportedClosedForms 𝓘(ℝ,ℂ) B 2 :=
    ⟨σ.val, (mem_compactlySupportedClosedForms _).mpr
      ⟨(mem_compactlySupportedForms _).mpr (isClosed_tsupport _).isCompact, σ.property⟩⟩
  have hz : compactlySupportedDeRhamCohomology.mk 𝓘(ℝ,ℂ) 2 τ = 0 := by
    apply compactlySupportedDeRhamCohomology.injective_integral (realOrientation B)
    rw [compactlySupportedDeRhamCohomology.integral_mk, map_zero]
    exact h
  rw [compactlySupportedDeRhamCohomology.mk_eq_zero_iff,
    exactCompactlySupportedForms_succ] at hz
  obtain ⟨η, -, hη⟩ := hz
  rw [deRhamCohomology.mk_eq_zero_iff, exactForms_succ]
  exact ⟨η, hη⟩

private theorem eq_smul_of_ker {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (S : Submodule ℝ V) (J : V →ₗ[ℝ] ℝ) (q : S →ₗ[ℝ] W)
    (hk : ∀ v : S, J v = 0 → q v = 0) {τ : S} (h : J τ = 1) (σ : S) : q σ = J σ • q τ := by
  have hz := hk (σ - J σ • τ) (by
    rw [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, h, smul_eq_mul, mul_one,
      sub_self])
  rwa [map_sub, map_smul, sub_eq_zero] at hz

/-- The class of a closed two-form is determined by its integral. -/
theorem deRhamClass_eq_integral_smul {σ τ : closedForms 𝓘(ℝ,ℂ) B 2}
    (h : integralTopForm (realOrientation B) τ.val.val = 1) :
    deRhamCohomology.mk 𝓘(ℝ,ℂ) 2 σ =
      integralTopForm (realOrientation B) σ.val.val • deRhamCohomology.mk 𝓘(ℝ,ℂ) 2 τ := by
  have hJ (η : SmoothForm 𝓘(ℝ,ℂ) B ℝ 2) :=
    SmoothForm.integralTopFormₗ_apply (realOrientation B) η
  rw [← hJ] at h ⊢
  exact eq_smul_of_ker (closedForms 𝓘(ℝ,ℂ) B 2) _ (deRhamCohomology.mk 𝓘(ℝ,ℂ) 2)
    (fun η hη ↦ deRhamClass_eq_zero_of_integral_eq_zero η ((hJ η.val).symm.trans hη)) h σ

/-- **The orientation of the fundamental class.** The period of a closed two-form on the
fundamental class is its integral for the complex orientation. -/
theorem deRhamPeriod_curveFundamentalClass (σ : closedForms 𝓘(ℝ,ℂ) B 2) :
    deRhamPeriodEquiv ℂ B 2 (deRhamCohomology.mk 𝓘(ℝ,ℂ) 2 σ) (curveFundamentalClass B) =
      integralTopForm (realOrientation B) σ.val.val := by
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
