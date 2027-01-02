module

import ComplexGeometry.Manifold.Flow.Estimate.TrajectoryChartBall
public import Mathlib.Analysis.Complex.Liouville
public import ComplexGeometry.Manifold.Flow.Local.HolomorphicTrajectory
import ComplexGeometry.Analysis.Flow.VelocityBounds

/-!
# Bounded representatives of an entire trajectory near a stationary point
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold Metric
open scoped ContDiff Manifold Topology NNReal

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {V : X → E} {γ : ℂ → X} {a : X}

/-- A trajectory whose image is bounded in one chart is stationary. -/
theorem IsHolomorphicTrajectory.eq_zero_of_chart_bound (h : IsHolomorphicTrajectory V γ)
    (hs : ∀ z, γ z ∈ (chartAt E a).source)
    (hb : Bornology.IsBounded (range (chartAt E a ∘ γ))) :
    V (γ 0) = 0 := by
  have hd : Differentiable ℂ (chartAt E a ∘ γ) :=
    fun z ↦ (h.hasDerivAt_chart (hs z)).differentiableAt
  have he : chartAt E a ∘ γ = fun _ ↦ chartAt E a (γ 0) :=
    funext fun z ↦ hd.apply_eq_apply_of_bounded hb z 0
  have hz := h.hasDerivAt_chart (hs 0)
  rw [he] at hz
  have hv : preferredToChart (hs 0) (V (γ 0)) = 0 :=
    hz.unique (hasDerivAt_const _ _)
  exact (map_eq_zero_iff _ (preferredToChart (hs 0)).injective).mp hv

variable [FiniteDimensional ℂ E] [T2Space X]

/-- Near a stationary point all bounded-time translates stay in a
single chart. An entire trajectory admitting a common time bound for
representatives of every image point is then stationary as well. -/
theorem IsHolomorphicVectorFieldAt.eventually_stationary (h : IsHolomorphicVectorFieldAt V a)
    (ha : V a = 0) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᶠ x in 𝓝 a, ∀ γ : ℂ → X, IsHolomorphicTrajectory V γ → γ 0 = x →
      (∀ w : ℂ, ∃ z : ℂ, ‖z‖ ≤ T ∧ γ z = γ w) → V x = 0 := by
  obtain ⟨r,_,K,hr,_,ht,hK,_⟩ := h.exists_velocity_ball
  let f := chartAt E a
  have hs : a ∈ f.source := mem_chart_source _ _
  have hpos := Real.exp_pos (T * K)
  have hn := (f.continuousAt hs).eventually
    (ball_mem_nhds (f a) (div_pos hr hpos))
  filter_upwards [hn,f.open_source.mem_nhds hs] with x hx hxs
  intro γ hg hγ hrep
  subst x
  have hd := (lt_div_iff₀ hpos).mp
    (show dist (f (γ 0)) (f a) < r / Real.exp (T * K) from hx)
  have hd₀ : dist (f (γ 0)) (f a) < r :=
    lt_of_le_of_lt (le_mul_of_one_le_right dist_nonneg
      (Real.one_le_exp (mul_nonneg hT K.coe_nonneg))) hd
  have hall (w : ℂ) : γ w ∈ f.source ∧ dist (f (γ w)) (f a) < r := by
    obtain ⟨z,hz,he⟩ := hrep w
    rw [← he]
    have he₀ : coordinateVelocity V a (f a) = 0 :=
      (coordinateVelocity_center V a).trans ha
    have he' := hg.mapsTo_chartBall (z := z) ht hxs hd₀
      (fun t ht' hi hder ↦ by
        have hu := dist_le_of_stationary_velocity (γ := fun u : ℝ ↦ f (γ (u * z)))
          hK (mem_closedBall_self hr.le) he₀ hz ht' hi hder
        simp only [Complex.ofReal_zero,zero_mul] at hu
        exact hu.trans_lt hd) 1 (right_mem_Icc.mpr zero_le_one)
    simpa only [Complex.ofReal_one,one_mul] using he'
  apply hg.eq_zero_of_chart_bound (a := a) (fun z ↦ (hall z).1)
  apply (isBounded_ball (x := f a) (r := r)).subset
  rintro y ⟨z,rfl⟩
  exact (hall z).2

end ComplexGeometry
