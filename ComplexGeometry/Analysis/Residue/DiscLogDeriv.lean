module

public import ComplexGeometry.Analysis.Disc.Trace.DiscZeros
public import ComplexGeometry.Analysis.Removable.RemovableQuotient
public import Mathlib.Analysis.Calculus.LogDeriv

/-!
# The polar part of a logarithmic derivative on a closed disc
-/

public section

open Filter Set Metric
open scoped Topology

namespace ComplexGeometry

private theorem analyticAt_logDeriv {g : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) :
    AnalyticAt ℂ (logDeriv g) x :=
  hg.deriv.div hg hn

/-- Near a zero the residue of the logarithmic derivative is its order. -/
theorem exists_analytic_logDeriv_sub {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hn : analyticOrderAt f x ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧
      ∀ᶠ z in 𝓝[≠] x, logDeriv f z = analyticOrderNatAt f x * (z - x)⁻¹ + g z := by
  obtain ⟨g, hg, hng, he⟩ := hf.analyticOrderAt_ne_top.mp hn
  let k (z : ℂ) := z - x
  let n := analyticOrderNatAt f x
  have he' : f =ᶠ[𝓝 x] (fun z ↦ k z ^ n) * g := he
  refine ⟨logDeriv g, analyticAt_logDeriv hg hng, eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [logDeriv_congr_nhds he', hg.eventually_analyticAt,
    hg.continuousAt.eventually_ne hng] with z hz ha hn'
  intro hne
  have hk : DifferentiableAt ℂ k z := differentiableAt_id.sub_const x
  have hd : logDeriv k z = (z - x)⁻¹ := by
    simp only [k, logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
  have hkp : AnalyticAt ℂ (fun w ↦ k w ^ n) z := by unfold k; fun_prop
  rw [hz, logDeriv_mul (f := fun w ↦ k w ^ n) z (pow_ne_zero n (sub_ne_zero.mpr hne)) hn'
    hkp.differentiableAt ha.differentiableAt, logDeriv_fun_pow hk, hd]

namespace IsWeierstrassDisc

variable {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (h : IsWeierstrassDisc f c r)

private theorem analyticAt_poles {s : Finset ℂ} {x : ℂ} (hx : x ∉ s) :
    AnalyticAt ℂ (fun z ↦ ∑ y ∈ s, (analyticOrderNatAt f y : ℂ) * (z - y)⁻¹) x := by
  refine s.analyticAt_fun_sum fun y hy ↦ analyticAt_const.mul
    ((analyticAt_id.sub analyticAt_const).inv ?_)
  exact sub_ne_zero.mpr (fun e ↦ hx ((show x = y from e).symm ▸ hy))

include h

/-- All singularities inside the circle are accounted for, including
coincident zeros. The equality is only needed on the circle. -/
theorem exists_regular_logDeriv :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedBall c r) ∧
      ∀ z ∈ sphere c r, logDeriv f z = H z +
        ∑ y ∈ h.zeros, (analyticOrderNatAt f y : ℂ) * (z - y)⁻¹ := by
  classical
  let R := fun z ↦ logDeriv f z - ∑ y ∈ h.zeros, (analyticOrderNatAt f y : ℂ) * (z - y)⁻¹
  have hr {x : ℂ} (hx : x ∈ closedBall c r) (hn : f x ≠ 0) : AnalyticAt ℂ R x :=
    (analyticAt_logDeriv (h.analytic x hx) hn).sub (analyticAt_poles
      (fun he ↦ hn (h.mem_zeros.mp he).2))
  refine ⟨fun z ↦ limUnder (𝓝[≠] z) R, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hn : f x = 0
    · have hz := h.mem_zeros.mpr ⟨hx, hn⟩
      obtain ⟨g, hg, he⟩ := exists_analytic_logDeriv_sub (h.analytic x hx) (h.order_ne_top hx)
      apply analyticAt_fill (hg.sub (analyticAt_poles (f := f) (Finset.notMem_erase x h.zeros)))
      filter_upwards [he] with z he'
      dsimp only [R, Pi.sub_apply]
      rw [he', ← Finset.sum_erase_add _ _ hz]
      ring
    exact analyticAt_fill (hr hx hn) .rfl
  · have hl : limUnder (𝓝[≠] z) R = R z :=
      ((hr (sphere_subset_closedBall hz) (h.boundary z hz)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).limUnder_eq
    dsimp only
    rw [hl]
    exact (sub_add_cancel _ _).symm

end IsWeierstrassDisc

end ComplexGeometry
