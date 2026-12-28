module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Removability of countable sets for continuous maps in several variables

Restrict to complex lines, use the one-variable Cauchy integral, and apply
Osgood's lemma. The exceptional set can have accumulation points.
-/

public section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem analyticOnNhd_of_countable_exception {f : E → F} {U S : Set E}
    (ho : IsOpen U) (hc : ContinuousOn f U) (hS : S.Countable)
    (hd : ∀ z ∈ U, z ∉ S → DifferentiableAt ℂ f z) : AnalyticOnNhd ℂ f U := by
  intro x hx
  apply hc.analyticAt_of_lineDifferentiableAt (ho.mem_nhds hx)
  intro y hy v
  by_cases hv : v = 0
  · subst v
    simpa only [LineDifferentiableAt,smul_zero,add_zero] using
      (differentiableAt_const (𝕜 := ℂ) (x := (0 : ℂ)) (f y))
  let L : ℂ → E := fun t ↦ y + t • v
  have hi : Injective L := fun _ _ h ↦ smul_left_injective ℂ hv (add_left_cancel h)
  have hL (t : ℂ) : DifferentiableAt ℂ L t := (differentiableAt_id.smul_const v).const_add y
  have hU : L ⁻¹' U ∈ 𝓝 0 := (hL 0).continuousAt.preimage_mem_nhds
    (ho.mem_nhds (by simpa [L] using hy))
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp hU
  let R : NNReal := ⟨r/2,(half_pos hr).le⟩
  have hR : 0 < R := half_pos hr
  have hw : MapsTo L (closedBall (0 : ℂ) R) U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hu
  have hcont := hc.comp (show ContinuousOn L (closedBall (0 : ℂ) R) from
    (show Differentiable ℂ L from hL).continuous.continuousOn) hw
  have hdiff : ∀ z ∈ ball (0 : ℂ) R \ (L ⁻¹' S), DifferentiableAt ℂ (f ∘ L) z :=
    fun z hz ↦ (hd (L z) (hw (ball_subset_closedBall hz.1)) hz.2).comp z (hL z)
  exact (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
    (hS.preimage hi) hcont hdiff hR).analyticAt.differentiableAt

end ComplexGeometry
