module

public import ComplexGeometry.Manifold.Flow.Local.HolomorphicTrajectory
public import ComplexGeometry.Topology.Homotopy.ReturnInterval
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Local Lipschitz bounds for the velocity on a chart ball
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold Metric
open scoped ContDiff Manifold Topology NNReal

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {V : X → E} {γ : ℂ → X} {a : X}

/-- The velocity expressed as a function of coordinates. -/
def coordinateVelocity (V : X → E) (a : X) : E → E :=
  chartVelocity V a ∘ (chartAt E a).symm

theorem coordinateVelocity_chart {x : X} (hx : x ∈ (chartAt E a).source) :
    coordinateVelocity V a (chartAt E a x) = chartVelocity V a x := by
  rw [coordinateVelocity,comp_apply,(chartAt E a).left_inv hx]

@[simp]
theorem coordinateVelocity_center (V : X → E) (a : X) :
    coordinateVelocity V a (chartAt E a a) = V a := by
  rw [coordinateVelocity_chart (mem_chart_source _ _),chartVelocity_self]

theorem IsHolomorphicTrajectory.hasDerivAt_coordinate {z : ℂ} {t : ℝ}
    (h : IsHolomorphicTrajectory V γ) (ht : γ (t * z) ∈ (chartAt E a).source) :
    HasDerivAt (fun r : ℝ ↦ chartAt E a (γ (r * z)))
      (z • coordinateVelocity V a (chartAt E a (γ (t * z)))) t := by
  rw [coordinateVelocity_chart ht]
  exact h.hasDerivAt_segment ht

variable [FiniteDimensional ℂ E]

theorem IsHolomorphicVectorFieldAt.exists_velocity_ball (h : IsHolomorphicVectorFieldAt V a) :
    ∃ (r M : ℝ) (K : ℝ≥0), 0 < r ∧ 0 < M ∧
      closedBall (chartAt E a a) r ⊆ (chartAt E a).target ∧
      LipschitzOnWith K (coordinateVelocity V a) (closedBall (chartAt E a a) r) ∧
      ∀ u ∈ closedBall (chartAt E a a) r, ‖coordinateVelocity V a u‖ ≤ M := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let c := chartAt E a a
  have ha : AnalyticAt ℂ (coordinateVelocity V a) c :=
    (analyticAt_symm_chart_iff a (mem_chart_source _ _)).mpr h
  have hc : ContDiffAt ℂ 1 (coordinateVelocity V a) c := ha.contDiffAt
  obtain ⟨K,s,hs,hK⟩ := hc.exists_lipschitzOnWith
  let M := ‖coordinateVelocity V a c‖ + 1
  have hb : ∀ᶠ u in 𝓝 c, ‖coordinateVelocity V a u‖ < M :=
    ha.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  have ht := (chartAt E a).open_target.mem_nhds
    ((chartAt E a).map_source (mem_chart_source E a))
  obtain ⟨r,hr,hi⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem ht (inter_mem hs hb))
  exact ⟨r,M,K,hr,by unfold M; positivity,fun _ hu ↦ (hi hu).1,
    hK.mono (fun _ hu ↦ (hi hu).2.1),fun _ hu ↦ le_of_lt (hi hu).2.2⟩

end ComplexGeometry
