module

public import ComplexGeometry.Analysis.PlaneCurve.VerticalCentre

/-!
# Transformation of vertical derivatives under a point blow-up
-/

@[expose] public noncomputable section

open Filter Set Metric Complex Real
open scoped Topology

namespace ComplexGeometry

variable {F G : ℂ × ℂ → ℂ} {z : ℂ} {m n j : ℕ}

theorem eventually_eq_of_eq_off_fst (hF : AnalyticAt ℂ F (0,z))
    (hG : AnalyticAt ℂ G (0,z))
    (he : ∀ᶠ p in 𝓝 ((0,z) : ℂ × ℂ), p.1 ≠ 0 → F p = G p) :
    F =ᶠ[𝓝 (0,z)] G := by
  filter_upwards [hF.eventually_analyticAt,hG.eventually_analyticAt,
    eventually_eventually_nhds.mpr he] with p hf hg hh
  by_cases hn : p.1 = 0
  · have ht : Tendsto (fun x : ℂ ↦ (x,p.2)) (𝓝[≠] 0) (𝓝 p) := by
      rw [show p = ((0 : ℂ),p.2) from Prod.ext hn rfl]
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    refine tendsto_nhds_unique_of_eventuallyEq (hf.continuousAt.tendsto.comp ht)
      (hg.continuousAt.tendsto.comp ht) ?_
    filter_upwards [ht.eventually hh,eventually_mem_nhdsWithin] with x hx hne
    exact hx hne
  · exact hh.self_of_nhds hn

/-- Local equation of the strict transform near a finite slope `z`
in the chart sending `(x,t)` to `(x,x*t)`. -/
structure IsPlaneTransformAt (F G : ℂ × ℂ → ℂ) (n : ℕ) (z : ℂ) : Prop where
  analytic : AnalyticAt ℂ G (0,z)
  equation : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,z), F (p.1,p.1*p.2) = p.1^n * G p

namespace IsPlaneTransformAt

theorem verticalDeriv_eq (h : IsPlaneTransformAt F G n z)
    (hF : AnalyticAt ℂ F (0,0)) (hj : j ≤ n) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (0,z),
      verticalDeriv j F (p.1,p.1*p.2) = p.1^(n-j) * verticalDeriv j G p := by
  refine eventually_eq_of_eq_off_fst
    ((analyticAt_verticalDeriv hF j).comp_of_eq
      (analyticAt_fst.prod (analyticAt_fst.mul analyticAt_snd)) (by simp))
    ((analyticAt_fst.pow _).mul (analyticAt_verticalDeriv h.analytic j)) ?_
  filter_upwards [eventually_eventually_nhds.mpr h.equation] with p hp hn
  have he : (fun t ↦ F (p.1,p.1*t)) =ᶠ[𝓝 p.2] (fun t ↦ p.1^n * G (p.1,t)) :=
    (show Tendsto (fun t ↦ (p.1,t)) (𝓝 p.2) (𝓝 p) from
      continuousAt_const.prodMk_nhds continuousAt_id).eventually hp
  apply mul_left_cancel₀ (pow_ne_zero j hn)
  change p.1^j * verticalDeriv j F (p.1,p.1*p.2) = p.1^j * (p.1^(n-j) * verticalDeriv j G p)
  rw [← verticalDeriv_scale, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
  exact (he.iteratedDeriv_eq j).trans (iteratedDeriv_const_mul_field _ (fun t ↦ G (p.1,t)))

end IsPlaneTransformAt

end ComplexGeometry
