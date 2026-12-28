module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Complex.Basic

/-!
# Differentiating a compactly supported average in the second factor
-/

public section

open Function Metric MeasureTheory
open scoped ContDiff

namespace ComplexGeometry

theorem fderiv_weighted_mean (K : ℂ → ℝ) (hk : Continuous K) (hs : HasCompactSupport K)
    (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (z v : ℂ) :
    fderiv ℝ (fun w ↦ ∫ t : ℂ, K t • f (w - t)) z v =
      ∫ t : ℂ, K t • fderiv ℝ f (z - t) v := by
  have hderiv (w t : ℂ) :
      HasFDerivAt (fun y => K t • f (y - t)) (K t • fderiv ℝ f (w - t)) w := by
    have hbase : HasFDerivAt (fun y => f (y - t)) (fderiv ℝ f (w - t)) w := by
      simpa using! (hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp w
        ((hasFDerivAt_id w).sub (hasFDerivAt_const t w))
    convert hbase.const_smul (K t) using 1
  have hcont : Continuous (fun p : ℂ × ℂ => K p.2 • fderiv ℝ f (p.1 - p.2)) :=
    (hk.comp continuous_snd).smul ((hf.continuous_fderiv (by simp)).comp
      (continuous_fst.sub continuous_snd))
  have hF := hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := volume) (F := fun w t : ℂ => K t • f (w - t))
    (x₀ := z) (u := Set.univ) (k := tsupport K) (s := tsupport K)
    Filter.univ_mem hs (isClosed_tsupport K).measurableSet hs.measure_lt_top.ne Set.Subset.rfl
    (by
      exact ((hk.comp continuous_snd).smul
        (hf.continuous.comp (continuous_fst.sub continuous_snd))).continuousOn) (by
      intro t ht w hw
      exact (hderiv w t).differentiableAt.differentiableWithinAt)
    (by
      have heq : (fun p : ℂ × ℂ => fderiv ℝ (fun w => K p.2 • f (w - p.2)) p.1) =
          (fun p : ℂ × ℂ => K p.2 • fderiv ℝ f (p.1 - p.2)) := by
        funext p
        exact (hderiv p.1 p.2).fderiv
      rw [heq]
      exact hcont.continuousOn)
  have hout (t : ℂ) (ht : t ∉ tsupport K) : K t = 0 := by
    exact image_eq_zero_of_notMem_tsupport ht
  have hwhole (w : ℂ) :
      (∫ t in tsupport K, K t • f (w - t)) = ∫ t : ℂ, K t • f (w - t) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    simp [hout t ht]
  have hrestrict :
      (∫ t in tsupport K, fderiv ℝ (fun w => K t • f (w - t)) z) =
        ∫ t : ℂ, K t • fderiv ℝ f (z - t) := by
    simp_rw [(hderiv z _).fderiv]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    simp [hout t ht]
  rw [hrestrict] at hF
  have hF' : HasFDerivAt (fun w => ∫ t : ℂ, K t • f (w - t))
      (∫ t : ℂ, K t • fderiv ℝ f (z - t)) z := by
    simpa only [hwhole] using hF
  rw [hF'.fderiv]
  have hint : Integrable (fun t : ℂ => K t • fderiv ℝ f (z - t)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hcont.comp (continuous_const.prodMk continuous_id)
    · exact hs.smul_right
  rw [ContinuousLinearMap.integral_apply hint]
  rfl

end ComplexGeometry
