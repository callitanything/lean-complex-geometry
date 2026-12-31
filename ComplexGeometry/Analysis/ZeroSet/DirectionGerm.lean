module

public import SeveralComplexVariables.AnalyticGerm.RelativePrimality
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# A direction in which a zero loses multiplicity

A nonzero germ vanishing at the center fails to divide at least one of
its first derivatives. The derivative can still vanish at the center.
-/

public section

open Filter Metric Set SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {f : E → ℂ}

/-- There is a straight line detecting a nonzero analytic germ. -/
theorem exists_line_ne_zero_of_germ (hf : AnalyticAt ℂ f x)
    (hn : ofAnalyticAt f hf ≠ 0) :
    ∃ v : E, ¬ (fun z : ℂ ↦ f (x + z • v)) =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hy : ∃ y ∈ ball x r, f y ≠ 0 := by
    by_contra h
    push Not at h
    apply (ofAnalyticAt_ne_zero_iff hf).mp hn
    filter_upwards [ball_mem_nhds x hr] with y hy
    exact h y hy
  obtain ⟨y, hy, hyn⟩ := hy
  let v := y - x
  let L : ℂ →L[ℂ] E := (1 : ℂ →L[ℂ] ℂ).smulRight v
  let U : Set ℂ := (fun z : ℂ ↦ x + L z) ⁻¹' ball x r
  have hU : IsPreconnected U := by
    apply Convex.isPreconnected
    have hc := ((convex_ball x r).translate_preimage_right x).linear_preimage
      (L.restrictScalars ℝ).toLinearMap
    convert hc using 1; rfl
  have hline : AnalyticOnNhd ℂ (fun z : ℂ ↦ f (x + z • v)) U := by
    intro z hz
    apply (hfr (x + z • v) hz).comp_of_eq
      (analyticAt_const.add (L.analyticAt z))
    rfl
  have hz : (0 : ℂ) ∈ U := by simpa [U, L] using (mem_ball_self hr : x ∈ ball x r)
  have ho : (1 : ℂ) ∈ U := by simpa [U, L, v] using hy
  refine ⟨v, ?_⟩
  intro hzero
  have he := hline.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hz hzero ho
  apply hyn
  simpa [v] using he

/-- Differentiation along a direction with finite vanishing order lowers that order. -/
theorem exists_direction_not_dvd (hf : AnalyticAt ℂ f x) (h0 : f x = 0)
    (hn : ofAnalyticAt f hf ≠ 0) :
    ∃ (v : E) (hd : AnalyticAt ℂ (fun y ↦ fderiv ℂ f y v) x),
      ¬ ofAnalyticAt f hf ∣ ofAnalyticAt (fun y ↦ fderiv ℂ f y v) hd := by
  obtain ⟨v, hv⟩ := exists_line_ne_zero_of_germ hf hn
  let L : ℂ →L[ℂ] E := (1 : ℂ →L[ℂ] ℂ).smulRight v
  let p : ℂ → E := fun z ↦ x + L z
  let F : ℂ → ℂ := f ∘ p
  have hp : AnalyticAt ℂ p 0 := analyticAt_const.add (L.analyticAt 0)
  have hp0 : p 0 = x := by simp [p]
  have hF : AnalyticAt ℂ F 0 := hf.comp_of_eq hp hp0
  have hF0 : F 0 = 0 := by simpa [F, hp0] using h0
  have hFn : ¬ F =ᶠ[𝓝 0] 0 := by simpa [F, p, L, Function.comp_def] using hv
  have hd : AnalyticAt ℂ (fun y ↦ fderiv ℂ f y v) x :=
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv
  refine ⟨v, hd, ?_⟩
  intro hdiv
  obtain ⟨a, ha⟩ := hdiv
  obtain ⟨g, hg, rfl⟩ := exists_rep a
  have he : (fun y ↦ fderiv ℂ f y v) =ᶠ[𝓝 x] (fun y ↦ f y * g y) := by
    change (fun y ↦ fderiv ℂ f y v) =ᶠ[𝓝 x] (f * g)
    apply ofAnalyticAt_eq_iff.mp
    simpa only [← ofAnalyticAt_mul] using ha
  have hpcont : Tendsto p (𝓝 0) (𝓝 x) := by
    rw [← hp0]
    exact hp.continuousAt
  have heline : (fun z ↦ fderiv ℂ f (p z) v) =ᶠ[𝓝 0]
      (fun z ↦ F z * g (p z)) := hpcont.eventually he
  have hderiv : deriv F =ᶠ[𝓝 0] (fun z ↦ fderiv ℂ f (p z) v) := by
    filter_upwards [hpcont.eventually hf.eventually_analyticAt] with z hz
    have hh := hz.differentiableAt.hasFDerivAt.comp_hasDerivAt z (L.hasDerivAt.const_add x)
    simpa [F, p, L] using hh.deriv
  have hgline : AnalyticAt ℂ (g ∘ p) 0 := hg.comp_of_eq hp hp0
  have hord : analyticOrderAt (deriv F) 0 =
      analyticOrderAt F 0 + analyticOrderAt (g ∘ p) 0 := by
    rw [analyticOrderAt_congr (hderiv.trans heline)]
    exact analyticOrderAt_fun_mul hF hgline
  have hle : analyticOrderAt F 0 ≤ analyticOrderAt (deriv F) 0 := by
    rw [hord]
    exact le_self_add
  have hstep : analyticOrderAt (deriv F) 0 + 1 = analyticOrderAt F 0 := by
    simpa [hF0] using hF.analyticOrderAt_deriv_add_one
  have htop : analyticOrderAt F 0 ≠ ⊤ := by
    intro h
    exact hFn (analyticOrderAt_eq_top.mp h)
  have hdtop : analyticOrderAt (deriv F) 0 ≠ ⊤ := by
    intro h
    apply htop
    rw [← hstep, h]
    simp
  have hlt : analyticOrderAt (deriv F) 0 < analyticOrderAt F 0 := by
    rw [← hstep]
    simpa using (ENat.add_lt_add_iff_left hdtop).2 (show (0 : ℕ∞) < 1 by simp)
  exact (not_lt_of_ge hle) hlt

end ComplexGeometry
