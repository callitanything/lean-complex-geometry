module

public import TauCeti.Analysis.Contour.Residue.Cutoff
public import ANNS.ChapterIII.WirtingerDerivative
public import ANNS.ChapterIII.TopCoefficient
public import ANNS.ChapterIII.LeviPair

/-!
# The residue as a plane integral in linear coordinates

Let `f` have an isolated singularity at `z₀` and let `χ` be a cutoff. The integral of
`2i ∂((1 - χ) f)/∂z̄` is `2πi` times the residue. In the coordinate `w = e z` the
integral of the form `f dw` acquires the factor `e(1)`.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Metric Set Filter TauCeti.Contour
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open scoped Topology Real ContDiff

namespace ComplexGeometry.PlaneResidue

variable {f : ℂ → ℂ} {z₀ c : ℂ} {R : ℝ} {χ : ℂ → ℝ}

/-- The exterior derivative of `F dz` on the frame `1`, `i`. -/
theorem extDeriv_dz (F : ℂ → ℂ) (z : ℂ) :
    extDeriv (fun y ↦ F y • TauCeti.dzForm) z ![1, I] = 2 * I * Wirtinger.Db F z 1 := by
  rw [TauCeti.extDeriv_smul_dzForm_apply,Wirtinger.Db,show I • (1 : ℂ) = I from mul_one I]
  linear_combination (-(fderiv ℝ F z I)) * I_mul_I

private theorem integral_Db_eq_residue (hz₀ : z₀ ∈ ball c R)
    (hfa : ∀ z ∈ closedBall c R, z ≠ z₀ → AnalyticAt ℂ f z)
    (hχ : ∀ z ∈ closedBall c R, ContDiffAt ℝ 1 χ z) (hχz₀ : χ =ᶠ[𝓝 z₀] 1)
    (hχR : ∀ z ∈ sphere c R, χ z = 0) :
    (∫ z in closedBall c R, 2 * I * Wirtinger.Db (fun y ↦ ((1 - χ y : ℝ) : ℂ) * f y) z 1) =
      2 * π * I * residue f z₀ := by
  rw [← integral_extDeriv_one_sub_mul_smul_dzForm_closedBall_eq_residue hz₀ hfa hχ hχz₀ hχR]
  exact setIntegral_congr_fun isClosed_closedBall.measurableSet fun z _ ↦ (extDeriv_dz _ z).symm

variable (e : ℂ ≃L[ℂ] (Fin 1 → ℂ))

theorem apply_one_ne_zero : e 1 0 ≠ 0 := fun h ↦ one_ne_zero (e.injective (funext fun i ↦ by
  rw [Subsingleton.elim i 0,h,map_zero,Pi.zero_apply]))

private theorem symm_coordinates (w : H 1) : e.symm w = (e 1 0)⁻¹ * w 0 := by
  have hc := apply_one_ne_zero e
  apply e.injective
  rw [e.apply_symm_apply]
  funext i
  have h := map_smul e ((e 1 0)⁻¹ * w 0) 1
  rw [smul_eq_mul,mul_one] at h
  rw [h,Subsingleton.elim i 0,Pi.smul_apply,smul_eq_mul,mul_right_comm,inv_mul_cancel₀ hc,one_mul]

theorem Db_coordinates (F : ℂ → ℂ) (w : H 1) (hF : DifferentiableAt ℝ F (e.symm w)) :
    Wirtinger.Db (F ∘ e.symm) w (OneOne.e 0) =
      (starRingEnd ℂ) (e 1 0)⁻¹ * Wirtinger.Db F (e.symm w) 1 := by
  have hd := (hF.hasFDerivAt.comp w (e.symm.hasFDerivAt (x := w) |>.restrictScalars ℝ)).fderiv
  have hb (v : H 1) : Wirtinger.Db (F ∘ e.symm) w v = Wirtinger.Db F (e.symm w) (e.symm v) := by
    rw [Wirtinger.Db,hd,Wirtinger.Db]
    change (fderiv ℝ F (e.symm w) (e.symm v) +
      I * fderiv ℝ F (e.symm w) (e.symm (I • v))) / 2 = _
    rw [map_smul]
  have h₀ : e.symm (OneOne.e 0) = (e 1 0)⁻¹ • (1 : ℂ) := by
    rw [symm_coordinates]
    simp [OneOne.e]
  rw [hb,h₀,Levi.Db_smul]

theorem integral_coordinates (Φ : ℂ → ℂ) (s : Set ℂ) (hs : MeasurableSet s) :
    ∫ w in e.symm ⁻¹' s, Φ (e.symm w) = (Complex.normSq (e 1 0) : ℂ) * ∫ z in s, Φ z := by
  let c := e 1 0
  have hc : c ≠ 0 := apply_one_ne_zero e
  let u : H 1 ≃ᵐ ℂ := MeasurableEquiv.funUnique (Fin 1) ℂ
  have hu : MeasurePreserving u := volume_preserving_funUnique (Fin 1) ℂ
  have h₁ : ∫ w in e.symm ⁻¹' s, Φ (e.symm w) = ∫ y in (fun z ↦ c * z) '' s, Φ (c⁻¹ * y) := by
    have h := hu.setIntegral_preimage_emb u.measurableEmbedding (fun y ↦ Φ (c⁻¹ * y))
      ((fun z ↦ c * z) '' s)
    refine Eq.trans ?_ h
    have hset : u ⁻¹' ((fun z ↦ c * z) '' s) = e.symm ⁻¹' s := by
      ext w
      rw [mem_preimage,mem_preimage,symm_coordinates]
      constructor
      · rintro ⟨z,hz,hw⟩
        have hw' : c * z = w 0 := hw
        rwa [← hw',inv_mul_cancel_left₀ hc]
      · exact fun hw ↦ ⟨_,hw,mul_inv_cancel_left₀ hc _⟩
    rw [hset]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    exact congrArg Φ (symm_coordinates e w)
  let L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ
  have hL (z : ℂ) : HasFDerivWithinAt (fun z ↦ c * z) L s z :=
    L.hasFDerivAt.hasFDerivWithinAt
  have hd : L.det = Complex.normSq c := by
    rw [← Algebra.norm_complex_apply,Algebra.norm_apply]
    rfl
  refine h₁.trans ((integral_image_eq_integral_abs_det_fderiv_smul (f := fun z ↦ c * z) volume hs
    (fun z _ ↦ hL z) (mul_right_injective₀ hc).injOn _).trans ?_)
  rw [hd,abs_of_nonneg (normSq_nonneg c),integral_smul,real_smul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun z ↦ congrArg Φ (inv_mul_cancel_left₀ hc z))

/-- The integral of the density of `∂̄((1 - χ) f dw)` in the coordinate `w = e z`. It is
`e(1)` times `2πi` times the residue of `f`, because `dw` is `e(1) dz`. -/
theorem integral_density (hz₀ : z₀ ∈ ball c R)
    (hfa : ∀ z ∈ closedBall c R, z ≠ z₀ → AnalyticAt ℂ f z)
    (hχ : ∀ z ∈ closedBall c R, ContDiffAt ℝ 1 χ z) (hχz₀ : χ =ᶠ[𝓝 z₀] 1)
    (hχR : ∀ z ∈ sphere c R, χ z = 0) :
    (∫ w in e.symm ⁻¹' ball c R, 2 * (I * Wirtinger.Db
      ((fun y ↦ ((1 - χ y : ℝ) : ℂ) * f y) ∘ e.symm) w (OneOne.e 0))) =
        e 1 0 * (2 * π * I * residue f z₀) := by
  let F : ℂ → ℂ := fun y ↦ ((1 - χ y : ℝ) : ℂ) * f y
  have hF : ∀ z ∈ closedBall c R, DifferentiableAt ℝ F z := by
    intro z hz
    by_cases h : z = z₀
    · subst h
      have hz : F =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [hχz₀] with y hy
        simp [F,hy]
      exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hz
    · have h₁ : DifferentiableAt ℝ (fun y ↦ ((1 - χ y : ℝ) : ℂ)) z :=
        ofRealCLM.differentiableAt.comp z
          ((differentiableAt_const _).sub ((hχ z hz).differentiableAt one_ne_zero))
      exact h₁.mul ((hfa z hz h).differentiableAt.restrictScalars ℝ)
  have h₁ : (∫ w in e.symm ⁻¹' ball c R, 2 * (I * Wirtinger.Db (F ∘ e.symm) w (OneOne.e 0))) =
      ∫ w in e.symm ⁻¹' ball c R,
        (fun z ↦ (starRingEnd ℂ) (e 1 0)⁻¹ * (2 * I * Wirtinger.Db F z 1)) (e.symm w) := by
    refine setIntegral_congr_fun (e.symm.continuous.measurable isOpen_ball.measurableSet)
      fun w hw ↦ ?_
    rw [Db_coordinates e F w (hF _ (ball_subset_closedBall hw))]
    ring
  refine h₁.trans ((integral_coordinates e
    (fun z ↦ (starRingEnd ℂ) (e 1 0)⁻¹ * (2 * I * Wirtinger.Db F z 1)) (ball c R)
    isOpen_ball.measurableSet).trans ?_)
  have hb : (ball c R : Set ℂ) =ᵐ[volume] closedBall c R := by
    rw [← ball_union_sphere]
    exact (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr (Measure.addHaar_sphere volume c R))).symm
  rw [integral_const_mul,setIntegral_congr_set hb,integral_Db_eq_residue hz₀ hfa hχ hχz₀ hχR]
  have hc := apply_one_ne_zero e
  rw [← mul_assoc]
  congr 1
  rw [map_inv₀,Complex.normSq_eq_conj_mul_self]
  have hc' : (starRingEnd ℂ) (e 1 0) ≠ 0 := (map_ne_zero _).mpr hc
  field_simp

/-- For `z ≠ 0` the coefficient `-χ(|z|²) c/z` is differentiable, and its derivative
`∂/∂z̄` is `-χ'(|z|²) c`. -/
theorem Db_logCoefficient {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ) (c : ℂ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun y : ℂ ↦ (-(χ (‖y‖ ^ 2) : ℂ)) * (c * y⁻¹)) z ∧
    Wirtinger.Db (fun y : ℂ ↦ (-(χ (‖y‖ ^ 2) : ℂ)) * (c * y⁻¹)) z 1 =
      -((deriv χ (‖z‖ ^ 2) : ℝ) : ℂ) * c := by
  have hn : HasFDerivAt (fun y : ℂ ↦ ‖y‖ ^ 2) (2 • innerSL ℝ z) z := hasStrictFDerivAt_norm_sq z |>.hasFDerivAt
  have hχ : HasDerivAt χ (deriv χ (‖z‖ ^ 2)) (‖z‖ ^ 2) :=
    ((hs.differentiable (by simp)) _).hasDerivAt
  have hu : HasFDerivAt (fun y : ℂ ↦ (-(χ (‖y‖ ^ 2) : ℂ)))
      (-(Complex.ofRealCLM.comp (deriv χ (‖z‖ ^ 2) • (2 • innerSL ℝ z)))) z :=
    (Complex.ofRealCLM.hasFDerivAt.comp z (hχ.comp_hasFDerivAt z hn)).neg
  have hh : DifferentiableAt ℂ (fun y : ℂ ↦ c * y⁻¹) z :=
    (differentiableAt_inv hz).const_mul c
  have hh' := hh.hasFDerivAt.restrictScalars ℝ
  refine ⟨(hu.mul hh').differentiableAt,?_⟩
  have hd := (hu.mul hh').fderiv
  let L := fderiv ℂ (fun y : ℂ ↦ c * y⁻¹) z
  have hL : L (Complex.I • (1 : ℂ)) = Complex.I * L 1 := by rw [map_smul,smul_eq_mul]
  have hv (v : ℂ) : fderiv ℝ (fun y : ℂ ↦ (-(χ (‖y‖ ^ 2) : ℂ)) * (c * y⁻¹)) z v =
      -(χ (‖z‖ ^ 2) : ℂ) * L v + c * z⁻¹ * -((deriv χ (‖z‖ ^ 2) * (2 * inner ℝ z v) : ℝ) : ℂ) := by
    refine (congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T v) hd).trans ?_
    simp [L]
    exact Or.inl (by ring)
  have h₁ : inner ℝ z (1 : ℂ) = z.re := by simp [Complex.inner]
  have h₂ : inner ℝ z (Complex.I • (1 : ℂ)) = z.im := by simp [Complex.inner]
  rw [Wirtinger.Db,hv,hv,hL,h₁,h₂]
  have hz' : z⁻¹ * ((z.re : ℂ) + z.im * Complex.I) = 1 := by
    rw [Complex.re_add_im]
    exact inv_mul_cancel₀ hz
  push_cast
  linear_combination (-(χ (‖z‖ ^ 2) : ℂ) * L 1 / 2) * Complex.I_mul_I -
    (c * ((deriv χ (‖z‖ ^ 2) : ℝ) : ℂ)) * hz'

end ComplexGeometry.PlaneResidue
