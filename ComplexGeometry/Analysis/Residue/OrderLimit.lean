module

import ComplexGeometry.Analysis.Residue.DiscLogDeriv
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Basic

/-!
# A scaled logarithmic derivative detects the order of a zero
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry

variable {f : ℂ → ℂ} {x : ℂ}

theorem tendsto_sub_mul_logDeriv (ha : AnalyticAt ℂ f x)
    (hn : analyticOrderAt f x ≠ ⊤) :
    Tendsto (fun z ↦ (z - x) * logDeriv f z) (𝓝[≠] x)
      (𝓝 (analyticOrderNatAt f x : ℂ)) := by
  obtain ⟨g,hg,he⟩ := exists_analytic_logDeriv_sub ha hn
  have h : ContinuousAt (fun z ↦ (analyticOrderNatAt f x : ℂ) + (z - x) * g z) x :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hg.continuousAt)
  have ht := h.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  simp only [sub_self,zero_mul,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [he,self_mem_nhdsWithin] with z hz hx
  rw [hz,mul_add,mul_left_comm,mul_inv_cancel₀ (sub_ne_zero.mpr hx),mul_one]

theorem analyticOrderNatAt_ne_zero_of_zero (ha : AnalyticAt ℂ f x)
    (hn : analyticOrderAt f x ≠ ⊤) (hz : f x = 0) :
    analyticOrderNatAt f x ≠ 0 := by
  intro he
  apply ha.analyticOrderAt_ne_zero.mpr hz
  rw [← ENat.natCast_toNat_eq_self.mpr hn]
  simp [show (analyticOrderAt f x).toNat = 0 from he]

end ComplexGeometry
