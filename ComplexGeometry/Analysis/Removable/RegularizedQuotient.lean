module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.Positivity.Finset

/-!
# Clearing a possible simple pole of an analytic quotient
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace ComplexGeometry

variable {a : ℂ} {r d : ℂ → ℂ}

/-- Clear a possible simple pole. The value at the center covers both
a simple zero and a nonvanishing denominator. -/
theorem exists_regularized_quotient (hr : AnalyticAt ℂ r a) (hd : AnalyticAt ℂ d a)
    (hz : d a = 0 → deriv d a ≠ 0) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R a ∧ R a = (if d a = 0 then r a / deriv d a else 0) ∧
      ∀ᶠ z in 𝓝[≠] a, d z ≠ 0 ∧ R z = (z - a) * (r z / d z) := by
  have hp : AnalyticAt ℂ (fun z : ℂ ↦ z - a) a :=
    analyticAt_id.fun_sub analyticAt_const
  by_cases h : d a = 0
  · have hn : dslope d a a ≠ 0 := by rw [dslope_same]; exact hz h
    have hh := hd.dslope a
    refine ⟨fun z ↦ r z / dslope d a z,hr.div hh hn,by simp [h,dslope_same],?_⟩
    filter_upwards [eventually_mem_nhdsWithin,
      (hh.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with z hza hs
    have hx : z - a ≠ 0 := sub_ne_zero.mpr hza
    have he := sub_smul_dslope d a z
    rw [h,sub_zero,smul_eq_mul] at he
    rw [← he]
    exact ⟨mul_ne_zero hx hs,by field_simp⟩
  · refine ⟨_,hp.fun_mul (hr.div hd h),by simp [h],?_⟩
    filter_upwards [(hd.continuousAt.eventually_ne h).filter_mono nhdsWithin_le_nhds] with z hz
    exact ⟨hz,rfl⟩

end ComplexGeometry
