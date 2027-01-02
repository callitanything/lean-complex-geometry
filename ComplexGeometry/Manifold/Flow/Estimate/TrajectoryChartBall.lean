module

public import ComplexGeometry.Manifold.Flow.Estimate.VelocityChartBall
import ComplexGeometry.Topology.Homotopy.ReturnInterval
import Mathlib.Analysis.Complex.Trigonometric

/-!
# First exit in chart coordinates for complex trajectories
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold Metric
open scoped ContDiff Manifold Topology NNReal

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {V : X → E} {γ : ℂ → X} {a : X}
  [FiniteDimensional ℂ E] [T2Space X] {r : ℝ} {z : ℂ}

/-- Test a bound on every initial interval on which the path is known
to stay in the closed chart ball. -/
theorem IsHolomorphicTrajectory.mapsTo_chartBall (h : IsHolomorphicTrajectory V γ)
    (ht : closedBall (chartAt E a a) r ⊆ (chartAt E a).target)
    (h₀ : γ 0 ∈ (chartAt E a).source) (hd : dist (chartAt E a (γ 0)) (chartAt E a a) < r)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1,
      MapsTo (fun u : ℝ ↦ chartAt E a (γ (u * z))) (Icc 0 t) (closedBall (chartAt E a a) r) →
      (∀ u ∈ Icc (0 : ℝ) t, HasDerivAt (fun v : ℝ ↦ chartAt E a (γ (v * z)))
        (z • coordinateVelocity V a (chartAt E a (γ (u * z)))) u) →
      dist (chartAt E a (γ (t * z))) (chartAt E a a) < r) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ (t * z) ∈ (chartAt E a).source ∧
      dist (chartAt E a (γ (t * z))) (chartAt E a a) < r := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let f := chartAt E a
  let C := closedBall (f a) r
  have hK : IsClosed (f.source ∩ f ⁻¹' C) := by
    have he : f.source ∩ f ⁻¹' C = f.symm '' C := by
      ext x
      constructor
      · exact fun hx ↦ ⟨f x,hx.2,f.left_inv hx.1⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨f.map_target (ht hy),show f (f.symm y) ∈ C by rwa [f.right_inv (ht hy)]⟩
    rw [he]
    exact ((isCompact_closedBall _ _).image_of_continuousOn
      (f.continuousOn_symm.mono ht)).isClosed
  have hc : Continuous (fun u : ℝ ↦ γ (u * z)) :=
    h.holomorphic.continuous.comp (Complex.continuous_ofReal.mul continuous_const)
  have he : γ ((0 : ℝ) * z) = γ 0 := by simp
  have hstart : γ ((0 : ℝ) * z) ∈ f.source ∩ f ⁻¹' ball (f a) r := he ▸ ⟨h₀,hd⟩
  have H := mapsTo_of_closed_prefix hc (f.isOpen_inter_preimage isOpen_ball)
    hK (show f.source ∩ f ⁻¹' ball (f a) r ⊆ f.source ∩ f ⁻¹' C from
      fun _ hx ↦ ⟨hx.1,ball_subset_closedBall hx.2⟩) hstart
  suffices MapsTo (fun u : ℝ ↦ γ (u * z)) (Icc 0 1) (f.source ∩ f ⁻¹' ball (f a) r) from
    fun _ hu ↦ this hu
  apply H
  intro t h₁ hi
  exact ⟨(hi (right_mem_Icc.mpr h₁.1)).1,hb t h₁ (fun _ hu ↦ (hi hu).2)
    (fun _ hu ↦ h.hasDerivAt_coordinate (hi hu).1)⟩

end ComplexGeometry
