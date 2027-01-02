module

import ComplexGeometry.Analysis.PowerResidue.PowerResidueIntegral
public import ComplexGeometry.Analysis.PowerResidue.Basic

/-!
# Dependence of the residue sum on holomorphic germs
-/

@[expose] public noncomputable section

open Filter Set Metric Polynomial
open scoped Topology

namespace ComplexGeometry

variable {m : ℕ} {F G H : ℂ → ℂ}

/-- Changing representatives of the input germ does not change the output germ. -/
theorem powerResidue_congr (hm : 0 < m) (he : F =ᶠ[𝓝 (0 : ℂ)] G) :
    powerResidue m F =ᶠ[𝓝 (0 : ℂ)] powerResidue m G := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [ball_mem_nhds (0 : ℂ) (pow_pos hr m)] with t ht
  by_cases ht0 : t = 0
  · rw [ht0, powerResidue_zero, powerResidue_zero, he.iteratedDeriv_eq]
  rw [powerResidue_of_ne _ _ ht0, powerResidue_of_ne _ _ ht0]
  apply Finset.sum_congr rfl
  intro z hz
  have hez : F z = G z := hr' (mem_ball_of_pow_eq hm hr (t := t) (by simpa using ht)
    ((mem_nthRootsFinset hm _).mp hz))
  rw [hez]

/-- A continuous candidate for the extended sum is determined by its values
on a punctured neighborhood. -/
theorem powerResidue_unique (hm : 0 < m) (hF : AnalyticAt ℂ F 0) (hG : ContinuousAt G 0)
    (he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (∑ z ∈ nthRootsFinset m t,
      F z / ((m : ℂ) * z ^ (m - 1))) = G t) :
    powerResidue m F =ᶠ[𝓝 (0 : ℂ)] G := by
  apply ((analyticAt_powerResidue hm hF).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hG).mp
  filter_upwards [he, self_mem_nhdsWithin] with t ht ht0
  exact (powerResidue_of_ne m F (show t ≠ 0 from ht0)).trans ht

theorem powerResidue_eq_of_ne (hm : 0 < m) (hF : AnalyticAt ℂ F 0) (hG : ContinuousAt G 0)
    (he : ∀ t : ℂ, t ≠ 0 → (∑ z ∈ nthRootsFinset m t,
      F z / ((m : ℂ) * z ^ (m - 1))) = G t) : powerResidue m F = G := by
  funext t
  by_cases ht : t = 0
  · subst t
    apply (powerResidue_unique hm hF hG ?_).eq_of_nhds
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he y hy
  exact (powerResidue_of_ne m F ht).trans (he t ht)

theorem powerResidue_add (hm : 0 < m) (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) :
    powerResidue m (F + G) = powerResidue m F + powerResidue m G := by
  apply powerResidue_eq_of_ne hm (hF.add hG)
    ((analyticAt_powerResidue hm hF).add (analyticAt_powerResidue hm hG)).continuousAt
  intro t ht
  simp only [Pi.add_apply, powerResidue_of_ne m _ ht, add_div, Finset.sum_add_distrib]

theorem powerResidue_mul_comp_pow (hm : 0 < m) (hF : AnalyticAt ℂ F 0) (hH : AnalyticAt ℂ H 0) :
    powerResidue m (fun z ↦ H (z ^ m) * F z) = H * powerResidue m F := by
  have hh : AnalyticAt ℂ (fun z ↦ H (z ^ m)) 0 :=
    hH.comp_of_eq (analyticAt_id.pow m) (zero_pow hm.ne')
  apply powerResidue_eq_of_ne hm (hh.fun_mul hF)
    (hH.mul (analyticAt_powerResidue hm hF)).continuousAt
  intro t ht
  rw [Pi.mul_apply, powerResidue_of_ne m F ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [(mem_nthRootsFinset hm _).mp hz, mul_div_assoc]

end ComplexGeometry
