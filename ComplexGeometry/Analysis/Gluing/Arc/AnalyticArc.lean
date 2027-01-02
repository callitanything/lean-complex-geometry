module

import ComplexGeometry.Analysis.Gluing.Arc.ConvergentArc
public import ComplexGeometry.Analysis.Gluing.Arc.ArcSubstitution
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Analysis.Gluing.Arc.TaylorArc
import ComplexGeometry.Analysis.Gluing.Normal.NormalSeries

/-!
# Analytic dependence of convergent arcs and identity of germs
-/

@[expose] public noncomputable section

open Function Finset
open scoped Topology NNReal ENNReal
open Filter

namespace ComplexGeometry.SeriesMajorant

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
theorem analyticAt_arc_sum [CompleteSpace V] {a : ℂ → ℕ → V}
    {d : ℂ → ℝ} {U : Set ℂ} {p : ℂ × ℂ} (ho : IsOpen U) (hd : Continuous d)
    (hp : p.1 ∈ U) (ht : ‖p.2‖ * d p.1 < 1)
    (ha : ∀ z ∈ U, ∀ n, AnalyticAt ℂ (fun w ↦ a w n) z)
    (hb : ∀ z ∈ U, ∀ n, ‖a z n‖ ≤ d z ^ n) :
    AnalyticAt ℂ (fun w : ℂ × ℂ ↦ (arc (a w.1)).sum w.2) p := by
  have hd0 : 0 ≤ d p.1 := by simpa using (norm_nonneg _).trans (hb _ hp 1)
  obtain ⟨r,hr,hr'⟩ := exists_between ht
  have hr0 : 0 ≤ r := (mul_nonneg (norm_nonneg _) hd0).trans hr.le
  let O := (Prod.fst ⁻¹' U) ∩ {w : ℂ × ℂ | ‖w.2‖ * d w.1 < r}
  have hO : IsOpen O := (ho.preimage continuous_fst).inter
    (isOpen_lt (continuous_snd.norm.mul (hd.comp continuous_fst)) continuous_const)
  simp only [arc_sum]
  refine analyticAt_tsum_of_summable_norm (f := fun n (w : ℂ × ℂ) ↦ w.2 ^ n • a w.1 n)
    (show p ∈ O from ⟨hp,hr⟩) hO (summable_geometric_of_lt_one hr0 hr') ?_ ?_
  · intro n w hw
    exact (analyticAt_snd.pow n).smul ((ha _ hw.1 n).comp analyticAt_fst)
  · intro n w hw
    have hz : 0 ≤ d w.1 := by simpa using (norm_nonneg _).trans (hb _ hw.1 1)
    exact (arc_term_le (hb _ hw.1) n w.2).trans
      (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hz) (le_of_lt hw.2) _)

theorem arc_eventuallyEq {a : ℕ → V} {b : ℕ → W}
    {g : V → W} {q : FormalMultilinearSeries ℂ V W}
    (h : HasFPowerSeriesAt g q 0) (hg : g 0 = 0)
    (ha : HasFPowerSeriesAt (arc a).sum (arc a) 0) (ha0 : a 0 = 0)
    (hb : HasFPowerSeriesAt (arc b).sum (arc b) 0) (hb0 : b 0 = 0)
    (he : ∀ n, 0 < n → b n = substArc q a n) :
    (arc b).sum =ᶠ[𝓝 0] g ∘ (arc a).sum := by
  have hx : HasFPowerSeriesAt g q ((arc a).sum 0) := by rwa [arc_zero,ha0]
  have hc := hx.comp ha
  have heq : b = substArc q a := by
    funext n
    rcases n.eq_zero_or_pos with rfl|hn
    · rw [hb0,substArc,FormalMultilinearSeries.coeff,hc.coeff_zero]
      simp [arc_zero,ha0,hg]
    · exact he n hn
  have ht : arc b = q.comp (arc a) := by rw [heq,substArc,arc_of_coeff]
  rw [← ht] at hc
  filter_upwards [hb.eventually_hasSum_sub,hc.eventually_hasSum_sub] with t hb' hc'
  exact hb'.unique hc'

end ComplexGeometry.SeriesMajorant
