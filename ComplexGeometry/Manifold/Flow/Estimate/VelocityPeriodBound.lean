module

import ComplexGeometry.Manifold.Flow.Estimate.TrajectoryChartBall
public import ComplexGeometry.Manifold.Flow.Estimate.VelocityChartBall
import ComplexGeometry.Analysis.Flow.ShortPeriod
import ComplexGeometry.Analysis.Flow.VelocityBounds

/-!
# Uniform separation of nonzero return times near any point
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold Metric
open scoped ContDiff Manifold Topology NNReal

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {V : X → E} {γ : ℂ → X} {a : X}
  [FiniteDimensional ℂ E] [T2Space X] {r : ℝ} {z : ℂ}

/-- The estimate is uniform over all starting points sufficiently close
to `a`. The field may vanish at `a` itself. -/
theorem IsHolomorphicVectorFieldAt.exists_return_bound (h : IsHolomorphicVectorFieldAt V a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in 𝓝 a, ∀ γ : ℂ → X, IsHolomorphicTrajectory V γ →
      γ 0 = x → V x ≠ 0 → ∀ z : ℂ, z ≠ 0 → γ z = x → δ ≤ ‖z‖ := by
  obtain ⟨r,M,K,hr,hM,ht,hK,hb⟩ := h.exists_velocity_ball
  let f := chartAt E a
  have ha : a ∈ f.source := mem_chart_source _ _
  have hn := (f.continuousAt ha).eventually
    (ball_mem_nhds (f a) (half_pos hr))
  let δ := min (r/2/M) (1 / ((K : ℝ) + 1))
  refine ⟨δ,by unfold δ; positivity,?_⟩
  filter_upwards [hn,f.open_source.mem_nhds ha] with x hx hs
  intro γ hg hγ hv z hz hzx
  by_contra! hlt
  have hm := (lt_div_iff₀ hM).mp (lt_of_lt_of_le hlt (min_le_left _ _))
  have hk := (lt_div_iff₀ (show 0 < (K : ℝ) + 1 by positivity)).mp
    (lt_of_lt_of_le hlt (min_le_right _ _))
  have hxs : γ 0 ∈ f.source := hγ ▸ hs
  have hxd : dist (f (γ 0)) (f a) < r / 2 := hγ ▸ hx
  have hall := hg.mapsTo_chartBall (z := z) ht hxs (hxd.trans (half_lt_self hr))
    (fun t ht' hi hd ↦ by
      have hd' := dist_le_of_bounded_velocity (γ := fun u : ℝ ↦ f (γ (u * z)))
        (W := coordinateVelocity V a) (z := z) ht' hd hM.le (fun u hu ↦ hb _ (hi hu))
      simp only [Complex.ofReal_zero,zero_mul] at hd'
      exact (dist_triangle _ _ _).trans_lt
        ((add_lt_add (hd'.trans_lt hm) hxd).trans_eq (add_halves r)))
  have hret : (fun u : ℝ ↦ f (γ (u * z))) 1 = (fun u : ℝ ↦ f (γ (u * z))) 0 := by
    simp [hzx,hγ]
  have hv' : coordinateVelocity V a (f (γ ((0 : ℝ) * z))) ≠ 0 := by
    simp only [Complex.ofReal_zero,zero_mul,hγ]
    exact (coordinateVelocity_chart (V := V) (a := a) hs).trans_ne (by
      change preferredToChart hs (V x) ≠ 0
      exact (map_ne_zero_iff _ (preferredToChart hs).injective).mpr hv)
  have H := one_le_norm_mul_of_return hK
    (γ := fun t : ℝ ↦ f (γ (t * z))) (fun t hu ↦ (hall t hu).2.le)
    (fun t hu ↦ hg.hasDerivAt_coordinate (hall t hu).1) hret hz hv'
  exact hk.not_ge (H.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg z)))

end ComplexGeometry
