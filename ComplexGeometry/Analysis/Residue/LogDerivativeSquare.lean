module

import ComplexGeometry.Analysis.Residue.OrderLimit
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic

/-!
# A finite zero is incompatible with a regular squared logarithmic derivative
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry

variable {f g : ℂ → ℂ} {x : ℂ}

/-- A germ with a zero of finite order cannot satisfy $f'^2=f^2 g$
with $g$ continuous at the center. -/
theorem ne_zero_of_deriv_sq_eq_mul (ha : AnalyticAt ℂ f x)
    (hn : analyticOrderAt f x ≠ ⊤) (hg : ContinuousAt g x)
    (he : ∀ᶠ z in 𝓝 x, deriv f z ^ 2 = f z ^ 2 * g z) : f x ≠ 0 := by
  intro hx
  have hn' := analyticOrderNatAt_ne_zero_of_zero ha hn hx
  have ht := (tendsto_sub_mul_logDeriv ha hn).pow 2
  have hc : ContinuousAt (fun z ↦ (z - x) ^ 2 * g z) x :=
    ((continuousAt_id.sub continuousAt_const).pow 2).mul hg
  have ht' := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  have hm : ∀ᶠ z in 𝓝[≠] x, f z ≠ 0 :=
    ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h ↦ hn (analyticOrderAt_eq_top.mpr h))
  have hz : (analyticOrderNatAt f x : ℂ) ^ 2 = (x - x) ^ 2 * g x := by
    refine tendsto_nhds_unique (ht.congr' ?_) ht'
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,hm] with z hz hz'
    simp only [logDeriv_apply,mul_pow,div_pow,hz,mul_div_cancel_left₀ _ (pow_ne_zero 2 hz')]
  simp [hn'] at hz

end ComplexGeometry
