module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# A removable quotient across a common zero locus

An identity of powers with a strictly larger exponent on the denominator
makes the quotient holomorphic, including at the common zeros, where division
in the field gives the extended value zero. This is the analytic step of
extracting lower-degree sections, for example in Compact Complex Surfaces,
second edition, VI §4.
-/

public section

open Set Metric Filter
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {U : Set E} {f g : E → ℂ} {a b : ℕ} {c : ℂ}

private theorem quotient_pow_eq (ha : 0 < a) (hab : a < b)
    {u v : ℂ} (h : u ^ a = c * v ^ b) :
    (u / v) ^ a = c * v ^ (b - a) := by
  by_cases hv : v = 0
  · simp [hv, ha.ne', (Nat.sub_pos_of_lt hab).ne']
  · have h' : u ^ a = c * (v ^ (b - a) * v ^ a) := by
      simpa [← pow_add, Nat.sub_add_cancel (le_of_lt hab)] using h
    rw [div_pow, h']
    field_simp

omit [FiniteDimensional ℂ E] in
private theorem continuousOn_div_of_pow_eq (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (ha : 0 < a) (hab : a < b) (he : ∀ z ∈ U, f z ^ a = c * g z ^ b) :
    ContinuousOn (fun z ↦ f z / g z) U := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  by_cases hxg : g x = 0
  · have hpow : ContinuousAt (fun z ↦ (f z / g z) ^ a) x := by
      have hcont : ContinuousAt (fun z ↦ c * g z ^ (b - a)) x :=
        continuousAt_const.mul ((hg.continuousOn.continuousAt (hU.mem_nhds hx)).pow _)
      apply hcont.congr
      filter_upwards [hU.mem_nhds hx] with z hz
      exact (quotient_pow_eq ha hab (he z hz)).symm
    have hzero : f x / g x = 0 := by simp [hxg]
    have hpt : Tendsto (fun z ↦ ‖(f z / g z) ^ a‖) (𝓝 x) (𝓝 0) := by
      simpa [hzero, ha.ne'] using hpow.norm.tendsto
    rw [ContinuousAt, hzero, Metric.tendsto_nhds]
    intro ε hε
    have hp : 0 < ε ^ a := pow_pos hε _
    have h := (Metric.tendsto_nhds.mp hpt) (ε ^ a) hp
    filter_upwards [h] with z hz
    simp only [Real.dist_eq, sub_zero, norm_pow, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hz
    simpa only [dist_zero_right] using
      (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le ha.ne').mp hz
  · exact (hf.continuousOn.continuousAt (hU.mem_nhds hx)).div
      (hg.continuousOn.continuousAt (hU.mem_nhds hx)) hxg

theorem differentiableOn_div_of_pow_eq (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (ha : 0 < a) (hab : a < b) (he : ∀ z ∈ U, f z ^ a = c * g z ^ b) :
    DifferentiableOn ℂ (fun z ↦ f z / g z) U := by
  have hq := continuousOn_div_of_pow_eq hU hf hg ha hab he
  intro x hx
  apply (hq.analyticAt_of_lineDifferentiableAt (hU.mem_nhds hx) ?_).differentiableAt.differentiableWithinAt
  intro y hy v
  let L : ℂ → E := fun t ↦ y + t • v
  have hL (t : ℂ) : DifferentiableAt ℂ L t :=
    (differentiableAt_id.smul_const v).const_add y
  have hL0 : L 0 = y := by simp [L]
  have hLU : L ⁻¹' U ∈ 𝓝 0 := by
    apply (hL 0).continuousAt.preimage_mem_nhds
    simpa [hL0] using hU.mem_nhds hy
  have hgd : ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ (g ∘ L) t := by
    filter_upwards [hLU] with t ht
    exact (hg.differentiableAt (hU.mem_nhds ht)).comp t (hL t)
  have hga : AnalyticAt ℂ (g ∘ L) 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr hgd
  have hqc : ContinuousAt ((fun z ↦ f z / g z) ∘ L) 0 := by
    apply ContinuousAt.comp
    · simpa [hL0] using hq.continuousAt (hU.mem_nhds hy)
    · exact (hL 0).continuousAt
  change DifferentiableAt ℂ ((fun z ↦ f z / g z) ∘ L) 0
  rcases hga.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · apply (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
    filter_upwards [hzero] with t ht
    change g (L t) = 0 at ht
    simp [ht]
  · apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hqc).differentiableAt
    filter_upwards [hne, Filter.Eventually.filter_mono nhdsWithin_le_nhds hLU] with t ht htu
    exact ((hf.differentiableAt (hU.mem_nhds htu)).comp t (hL t)).div
      ((hg.differentiableAt (hU.mem_nhds htu)).comp t (hL t)) ht

end ComplexGeometry
