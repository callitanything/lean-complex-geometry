module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-!
# The leading terms of the Weierstrass function and its derivative
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry

variable (P : PeriodPair)

theorem eventually_notMem_lattice (x : ℂ) :
    ∀ᶠ z in 𝓝[≠] x, z ∉ P.lattice := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (P.compl_lattice_sdiff_singleton_mem_nhds x),
    self_mem_nhdsWithin] with z hz hx
  exact fun h ↦ hz ⟨h,hx⟩

theorem tendsto_sq_mul_weierstrassP :
    Tendsto (fun z ↦ z ^ 2 * P.weierstrassP z) (𝓝[≠] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun z ↦ z ^ 2 * P.weierstrassPExcept 0 z + 1) 0 :=
    ((continuousAt_id.pow 2).mul (P.analyticAt_weierstrassPExcept 0).continuousAt).add
      continuousAt_const
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simpa [show z ≠ 0 from hz] using
    (P.ite_eq_one_sub_sq_mul_weierstrassP 0 (zero_mem _) z).symm

theorem tendsto_cube_mul_derivWeierstrassP :
    Tendsto (fun z ↦ z ^ 3 * P.derivWeierstrassP z) (𝓝[≠] 0) (𝓝 (-2)) := by
  have hc : ContinuousAt (fun z ↦ z ^ 3 * P.derivWeierstrassPExcept 0 z + (-2)) 0 :=
    ((continuousAt_id.pow 3).mul (P.analyticAt_derivWeierstrassPExcept 0).continuousAt).add
      continuousAt_const
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  simp only [zero_pow (by decide : 3 ≠ 0),zero_mul,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [← P.derivWeierstrassPExcept_sub 0 z]
  simp only [Submodule.coe_zero,sub_zero,mul_sub,mul_div_cancel₀ _
    (pow_ne_zero 3 (show z ≠ 0 from hz))]
  rfl

theorem analyticAt_weierstrassP_sub (Q : PeriodPair) :
    AnalyticAt ℂ (fun z ↦ P.weierstrassP z - Q.weierstrassP z) 0 := by
  refine ((P.analyticAt_weierstrassPExcept 0).sub (Q.analyticAt_weierstrassPExcept 0)).congr
    (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [← P.weierstrassPExcept_add 0 z,← Q.weierstrassPExcept_add 0 z]
  simp

end ComplexGeometry
