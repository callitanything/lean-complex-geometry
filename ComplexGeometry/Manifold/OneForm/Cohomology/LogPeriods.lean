module

public import ComplexGeometry.Manifold.OneForm.Cohomology.DeRhamPeriods
public import ComplexGeometry.Topology.Winding.Period
import ComplexGeometry.Manifold.OneForm.Integral.SmoothRepresentative

/-!
# Periods of the logarithmic form of a nonvanishing function

For a smooth function `f` without zeros, the real part of `df / (2πi f)` has the winding
number of `f` as its period on every loop.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Manifold ContDiff

namespace ComplexGeometry

open Singular ANNS.LineClass

/-- A logarithm along a smooth curve in the punctured plane, by integration. -/
theorem exists_log_curve {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) (h : ∀ t, g t ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ (∀ t, (Exp (L t)).val = g t) ∧
      L 1 - L 0 = ∫ t in (0 : ℝ)..1, deriv g t / (period * g t) := by
  have hc : Continuous fun t ↦ deriv g t / (period * g t) :=
    (hg.continuous_deriv le_rfl).div (continuous_const.mul hg.continuous)
      fun t ↦ mul_ne_zero period_ne (h t)
  let F : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, deriv g s / (period * g s)
  have hF (t : ℝ) : HasDerivAt F (deriv g t / (period * g t)) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  let G : ℝ → ℂ := fun t ↦ g t * Complex.exp (-(F t * period))
  have hG (t : ℝ) : HasDerivAt G 0 t := by
    have h₁ := ((hg.differentiable one_ne_zero) t).hasDerivAt
    have h₂ := h₁.mul (((hF t).mul_const period).neg.cexp)
    refine h₂.congr_deriv ?_
    change deriv g t * Complex.exp (-(F t * period)) +
      g t * (Complex.exp (-(F t * period)) * -(deriv g t / (period * g t) * period)) = 0
    have h₃ : g t * (deriv g t / (period * g t) * period) = deriv g t := by
      have := h t
      have := period_ne
      field_simp
    linear_combination -Complex.exp (-(F t * period)) * h₃
  have hconst (t : ℝ) : G t = G 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hG s).differentiableAt) (fun s ↦ (hG s).deriv) t 0
  let c := Complex.log (g 0) / period
  refine ⟨fun t ↦ F t + c, (continuous_iff_continuousAt.mpr
    fun t ↦ (hF t).continuousAt).add continuous_const, fun t ↦ ?_, ?_⟩
  · change Complex.exp ((F t + c) * period) = g t
    have h₁ : g t * Complex.exp (-(F t * period)) = g 0 := by
      simpa [G, F] using hconst t
    rw [add_mul, Complex.exp_add, div_mul_cancel₀ _ period_ne, Complex.exp_log (h 0), ← h₁,
      mul_comm (g t), ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · simp [F]

/-- The winding number of a smooth loop in the punctured plane is an integral. -/
theorem turn_eq_integral {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g) (h : ∀ t, g t ≠ 0)
    (h₁ : g 0 = g 1) :
    (Winding.turn (fun t : unitInterval ↦ g t) : ℂ) =
      ∫ t in (0 : ℝ)..1, deriv g t / (period * g t) := by
  obtain ⟨L, hL, he, hi⟩ := exists_log_curve hg h
  have ht := Winding.cast_turn (L := fun t : unitInterval ↦ L t)
    (hL.comp continuous_subtypeVal) (fun t ↦ he t)
  rw [← hi, ht]
  change L 1 - L 0 - Winding.reference (g 1) + Winding.reference (g 0) = L 1 - L 0
  rw [h₁]
  ring

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PathConnectedSpace M]

/-- The real part of `df / (2πi f)`. -/
def windingForm (f : M → ℂ) : RealOneForm E M := fun x ↦
  (Complex.reCLM.comp ((period * f x)⁻¹ • ContinuousLinearMap.id ℝ ℂ)).comp
    (mvfderiv 𝓘(ℝ,E) f x)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [PathConnectedSpace M] in
theorem windingForm_apply (f : M → ℂ) (x : M) (v : TangentSpace 𝓘(ℝ,E) x) :
    windingForm f x v = ((period * f x)⁻¹ * mvfderiv 𝓘(ℝ,E) f x v).re := rfl

/-- The period of the real part of `df / (2πi f)` is the winding number of `f`. -/
theorem deRhamPeriodEquiv_log (f : C(M, ℂ)) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ f)
    (h : ∀ x, f x ≠ 0) (α : closedOneForms E M)
    (hα : α.val = windingForm f)
    (c : FirstHomology M) :
    deRhamPeriodEquiv E M 1 (firstDeRhamFormEquiv E M (Submodule.Quotient.mk α)) c =
      (Winding.periods f h c : ℝ) := by
  let x : M := Classical.arbitrary M
  obtain ⟨γ, u, rfl, hu, he, -⟩ := exists_smooth_hurewicz E x c
  rw [deRhamPeriodEquiv_loop_integral α γ hu he, Winding.periods_hurewicz]
  have hg : ContDiff ℝ ∞ (f ∘ u) := contMDiff_iff_contDiff.mp (hf.comp hu)
  have hc (t : ℝ) : α.val.coeff u t 1 = (deriv (f ∘ u) t / (period * (f ∘ u) t)).re := by
    have h₁ := mvfderiv_comp t ((hf (u t)).mdifferentiableAt (by simp))
      ((hu t).mdifferentiableAt (by simp))
    have h₂ : mvfderiv 𝓘(ℝ) (f ∘ u) t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) =
        deriv (f ∘ u) t := by
      rw [mvfderiv_eq_fderiv]
      rfl
    rw [h₁] at h₂
    rw [div_eq_inv_mul, ← h₂, hα]
    rfl
  have hg' : ContDiff ℝ 1 (f ∘ u) := hg.of_le (by simp)
  have hl : (f ∘ u) 0 = (f ∘ u) 1 := by
    have h₀ := he 0
    have h₁ := he 1
    rw [γ.source] at h₀
    rw [γ.target] at h₁
    exact congrArg f (h₀.trans h₁.symm)
  have ht := turn_eq_integral hg' (fun t ↦ h (u t)) hl
  have hi : IntervalIntegrable (fun t ↦ deriv (f ∘ u) t / (period * (f ∘ u) t)) volume 0 1 :=
    ((hg'.continuous_deriv le_rfl).div (continuous_const.mul hg'.continuous)
      fun t ↦ mul_ne_zero period_ne (h (u t))).intervalIntegrable _ _
  have hr := Complex.reCLM.intervalIntegral_comp_comm hi
  rw [← ht] at hr
  simp only [hc]
  refine hr.trans ?_
  change ((Winding.turn (fun t : unitInterval ↦ (f ∘ u) t) : ℤ) : ℂ).re = _
  rw [Complex.intCast_re]
  have hp : (fun t : unitInterval ↦ (f ∘ u) t) = f ∘ γ := funext fun t ↦ congrArg f (he t)
  rw [hp]

end ComplexGeometry
