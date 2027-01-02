module

import ComplexGeometry.Manifold.Flow.Estimate.BoundedTrajectory
import ComplexGeometry.Topology.Lattice.LatticeCoordinates
public import ComplexGeometry.Manifold.Flow.Local.HolomorphicTrajectory
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Zeros of a field exclude nearby nonconstant orbits with bounded lattice scales
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold Metric
open scoped ContDiff Manifold Topology NNReal

namespace ComplexGeometry



theorem exists_time_bound_of_bounded_scale (L : Submodule ℤ ℂ)
    [DiscreteTopology L] [IsZLattice ℝ L] (M : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (X : Type*) (γ : ℂ → X) (a : ℂ), a ≠ 0 → ‖a‖ ≤ M →
      (∀ v ∈ L, Periodic γ (a * v)) → ∀ w : ℂ, ∃ z : ℂ, ‖z‖ ≤ T ∧ γ z = γ w := by
  obtain ⟨K,hK,hrep⟩ := exists_compact_lattice_representatives L
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  refine ⟨max M 0 * max C 0,by positivity,?_⟩
  intro X γ a ha hm hper w
  obtain ⟨u,hu⟩ := hrep (w/a)
  refine ⟨a * (w/a + (u : ℂ)),?_,?_⟩
  · rw [norm_mul]
    exact mul_le_mul (hm.trans (le_max_left _ _)) ((hC _ hu).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  · rw [mul_add,mul_div_cancel₀ _ ha]
    exact hper u u.property w

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [T2Space X]
  {V : X → E}

theorem IsHolomorphicVectorFieldAt.ne_zero_of_frequent_periods {x : X}
    (h : IsHolomorphicVectorFieldAt V x) (L : Submodule ℤ ℂ)
    [DiscreteTopology L] [IsZLattice ℝ L] {M : ℝ}
    (hf : ∃ᶠ y in 𝓝 x, V y ≠ 0 ∧ ∃ (γ : ℂ → X) (a : ℂ),
      IsHolomorphicTrajectory V γ ∧ γ 0 = y ∧ a ≠ 0 ∧ ‖a‖ ≤ M ∧
        ∀ v ∈ L, Periodic γ (a * v)) :
    V x ≠ 0 := by
  intro hx
  obtain ⟨T,hT,hb⟩ := exists_time_bound_of_bounded_scale L M
  obtain ⟨y,⟨hy,γ,a,hγ,he,ha,hm,hp⟩,hz⟩ :=
    (hf.and_eventually (h.eventually_stationary hx hT)).exists
  exact hy (hz γ hγ he (hb X γ a ha hm hp))

end ComplexGeometry
