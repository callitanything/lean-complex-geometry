module

import ComplexGeometry.Analysis.Hypersurface.Extremum.HypersurfaceMinimum
public import ComplexGeometry.Topology.Connectedness.LocalImaginaryMinimum
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
import ComplexGeometry.Manifold.Chart.ChartFunctions
import Mathlib.Analysis.Complex.AbsMax

/-!
# Minimum principles in the ambient manifold and on a hypersurface
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {M : Type} {E : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] {Z : Set M} {x : M}

theorem constantAtImaginaryMin_of_contMDiff {f : M → ℂ}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f) : ConstantAtImaginaryMin f := by
  intro x hm
  let e := chartAt E x
  have hs : x ∈ e.source := mem_chart_source E x
  have ht : e x ∈ e.target := e.map_source hs
  have hsymm : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hs] using (e.continuousAt_symm ht).tendsto
  have hchart : Tendsto e (𝓝 x) (𝓝 (e x)) := (e.continuousAt hs).tendsto
  let F : E → ℂ := f ∘ e.symm
  have hsmooth : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ F (e x) := by
    have hh : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e.symm (e x) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) ht
    apply ContMDiffAt.comp _ _ hh
    simpa only [e.left_inv hs] using hf.contMDiffAt
  have hdiff : ∀ᶠ z in 𝓝 (e x), DifferentiableAt ℂ F z := by
    have hc : ContDiffAt ℂ 1 F (e x) := hsmooth.contDiffAt.of_le (by simp)
    obtain ⟨O, hO, hd⟩ := hc.contDiffOn le_rfl (by simp)
    obtain ⟨A, hAO, hAo, hxA⟩ := mem_nhds_iff.mp hO
    filter_upwards [hAo.mem_nhds hxA] with z hz
    exact (hd.differentiableOn (by simp) z (hAO hz)).differentiableAt (Filter.mem_of_superset (hAo.mem_nhds hz) hAO)
  have hmin : ∀ᶠ z in 𝓝 (e x), (F (e x)).im ≤ (F z).im := by
    have hh := hsymm.eventually hm
    simpa only [F, Function.comp_apply, e.left_inv hs] using hh
  let G : E → ℂ := fun z ↦ (1 - Complex.I * (F z - F (e x)))⁻¹
  have hG0 : G (e x) = 1 := by simp [G]
  have hnonzero : ∀ᶠ z in 𝓝 (e x), 1 - Complex.I * (F z - F (e x)) ≠ 0 := by
    have hc := ((differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const Complex.I).mul
      (hdiff.self_of_nhds.sub (differentiableAt_const (F (e x)))))).continuousAt
    exact hc.eventually_ne (by simp)
  have hdG : ∀ᶠ z in 𝓝 (e x), DifferentiableAt ℂ G z := by
    filter_upwards [hdiff, hnonzero] with z hz hn
    exact ((differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const Complex.I).mul
      (hz.sub (differentiableAt_const (F (e x)))))).inv hn
  have hmax : IsLocalMax (norm ∘ G) (e x) := by
    filter_upwards [hmin] with z hz
    have hre : (1 : ℝ) ≤ (1 - Complex.I * (F z - F (e x))).re := by
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.sub_im, zero_mul, one_mul, zero_sub]
      linarith
    have hnorm : (1 : ℝ) ≤ ‖1 - Complex.I * (F z - F (e x))‖ :=
      hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    change ‖G z‖ ≤ ‖G (e x)‖
    rw [hG0, norm_one]
    change ‖(1 - Complex.I * (F z - F (e x)))⁻¹‖ ≤ 1
    rw [norm_inv]
    exact (inv_le_one₀ (by linarith)).2 hnorm
  have hconst : ∀ᶠ z in 𝓝 (e x), F z = F (e x) := by
    filter_upwards [Complex.eventually_eq_of_isLocalMax_norm hdG hmax] with z hz
    have hz' : (1 - Complex.I * (F z - F (e x)))⁻¹ = 1 := by simpa [G, hG0] using hz
    have hh := congrArg Inv.inv hz'
    simp only [inv_inv, inv_one] at hh
    have hzero : Complex.I * (F z - F (e x)) = 0 := by linear_combination -hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero)
  filter_upwards [hchart.eventually hconst, e.open_source.mem_nhds hs] with y hy hys
  simpa only [F, Function.comp_apply, e.left_inv hs, e.left_inv hys] using hy

/-- This includes points where every local defining equation has zero
differential. -/
theorem IsAnalyticHypersurface.eventually_eq_of_im_min [FiniteDimensional ℂ E]
    (h : IsAnalyticHypersurface E Z) (hx : x ∈ Z) {f : M → ℂ}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x)
    (hm : ∀ᶠ y in 𝓝 x, y ∈ Z → (f x).im ≤ (f y).im) :
    ∀ᶠ y in 𝓝 x, y ∈ Z → f y = f x := by
  let e := chartAt E x
  have hs : x ∈ e.source := mem_chart_source E x
  have ht : e x ∈ e.target := e.map_source hs
  have hsymm : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hs] using (e.continuousAt_symm ht).tendsto
  have hchart : Tendsto e (𝓝 x) (𝓝 (e x)) := (e.continuousAt hs).tendsto
  obtain ⟨F, hF, hne, heq⟩ := h.exists_chart_equation hs
  change ∀ᶠ z in 𝓝 (e x), e.symm z ∈ Z ↔ F z = 0 at heq
  have hF0 : F (e x) = 0 := heq.self_of_nhds.mp (by simpa only [e.left_inv hs] using hx)
  have ha : AnalyticAt ℂ (f ∘ e.symm) (e x) :=
    (analyticAt_symm_chart_iff x hs).mpr hf
  have hmin : ∀ᶠ z in 𝓝 (e x), F z = 0 →
      ((f ∘ e.symm) (e x)).im ≤ ((f ∘ e.symm) z).im := by
    filter_upwards [hsymm.eventually hm, heq] with z hz hE hzero
    simpa only [Function.comp_apply, e.left_inv hs] using hz (hE.mpr hzero)
  have hconst := eventually_eq_of_im_min_on_zeroSet hF hF0 hne ha hmin
  filter_upwards [hchart.eventually hconst, hchart.eventually heq,
    e.open_source.mem_nhds hs] with y hy hE hys hyZ
  have hz : F (e y) = 0 := hE.mp (by simpa only [e.left_inv hys] using hyZ)
  have hh := hy hz
  change (f ∘ e.symm) (e y) = (f ∘ e.symm) (e x) at hh
  simpa only [Function.comp_apply, e.left_inv hs, e.left_inv hys] using hh

end ComplexGeometry
