module

import ComplexGeometry.Topology.Lattice.LatticeCoordinates
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Uniform radii for local functions on a compact translation quotient
-/

public section

open Metric Filter
open scoped Topology

namespace ComplexGeometry

private theorem extend_on_smaller_ball (x : ℂ) {r : ℝ} (hr : 0 < r) (f : ℂ → ℂ)
    (hf : ContinuousOn f (ball x (2 * r))) :
    ∃ g : ℂ → ℂ, Continuous g ∧ ∀ z ∈ ball x r, f z = g z := by
  let R : ℂ → ℂ := fun z => x + (r / max r ‖z - x‖) • (z - x)
  have hden (z : ℂ) : max r ‖z - x‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le hr (le_max_left _ _))
  have hR : Continuous R := by
    dsimp [R]
    have ha : Continuous (fun z : ℂ => r / max r ‖z - x‖) :=
      continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm)
        (fun z => hden z)
    have hb : Continuous (fun z : ℂ => (r / max r ‖z - x‖) • (z - x)) :=
      ha.smul (continuous_id.sub continuous_const)
    exact continuous_const.add hb
  have hRmem (z : ℂ) : R z ∈ ball x (2 * r) := by
    rw [mem_ball, dist_eq_norm]
    have hnorm : ‖R z - x‖ = (r / max r ‖z - x‖) * ‖z - x‖ := by
      dsimp [R]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact div_nonneg hr.le (le_of_lt (lt_of_lt_of_le hr (le_max_left _ _)))
    rw [hnorm]
    have hle : (r / max r ‖z - x‖) * ‖z - x‖ ≤ r := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (lt_of_lt_of_le hr (le_max_left _ _))).2
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
    linarith
  refine ⟨f ∘ R, ?_, ?_⟩
  · exact hf.comp_continuous hR hRmem
  · intro z hz
    have hz' : ‖z - x‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
    have heq : R z = z := by
      dsimp [R]
      simp [max_eq_left hz'.le, hr.ne']
    simp [heq]

theorem uniform_lattice_charts (B : Submodule ℤ ℂ) [DiscreteTopology B] [IsZLattice ℝ B]
    (P : ℂ → (ℂ → ℂ) → Prop)
    (hex : ∀ x, ∃ f, ∀ᶠ z in 𝓝 x, P z f)
    (hcont : ∀ z f, P z f → ContinuousAt f z)
    (hcongr : ∀ z f g, P z f → f =ᶠ[𝓝 z] g → P z g)
    (hshift : ∀ z f, P z f → ∀ u ∈ B, P (z - u) (fun w ↦ f (w + u))) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : ℂ, ∃ f : ℂ → ℂ, Continuous f ∧ ∀ z ∈ ball x r, P z f := by
  classical
  choose f hf using hex
  let U : ℂ → Set ℂ := fun x => interior {z | P z (f x)}
  have hUopen (x : ℂ) : IsOpen (U x) := isOpen_interior
  have hUcover : Set.univ ⊆ ⋃ x, U x := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    exact mem_interior_iff_mem_nhds.mpr (hf x)
  obtain ⟨C, hC, hrep⟩ := exists_compact_lattice_representatives B
  obtain ⟨δ, hδ, hδcover⟩ := lebesgue_number_lemma_of_metric hC hUopen
    (Set.Subset.trans (Set.subset_univ C) hUcover)
  refine ⟨δ / 2, by positivity, ?_⟩
  intro x
  obtain ⟨u, hu⟩ := hrep x
  obtain ⟨t, ht⟩ := hδcover (x + (u : ℂ)) hu
  let g : ℂ → ℂ := fun z => f t (z + (u : ℂ))
  have hp (z : ℂ) (hz : z ∈ ball x δ) : P z g := by
    have hz' : z + (u : ℂ) ∈ ball (x + (u : ℂ)) δ := by
      simpa [mem_ball, dist_eq_norm] using hz
    have hp' : P (z + (u : ℂ)) (f t) := interior_subset (ht hz')
    have hp'' := hshift (z + (u : ℂ)) (f t) hp' u u.property
    simpa [g] using hp''
  have hg : ContinuousOn g (ball x δ) := by
    intro z hz
    have hz' : z + (u : ℂ) ∈ ball (x + (u : ℂ)) δ := by
      simpa [mem_ball, dist_eq_norm] using hz
    have hp'' : P (z + (u : ℂ)) (f t) := interior_subset (ht hz')
    have htcont : ContinuousAt (fun w : ℂ => w + (u : ℂ)) z :=
      (continuous_id.add continuous_const).continuousAt
    exact (ContinuousAt.comp (f := fun w : ℂ => w + (u : ℂ)) (x := z)
      (hcont _ _ hp'') htcont).continuousWithinAt
  obtain ⟨q, hq, hqeq⟩ := extend_on_smaller_ball x (show 0 < δ / 2 by positivity) g (by
    have heq : 2 * (δ / 2) = δ := by ring
    rw [heq]
    exact hg)
  refine ⟨q, hq, ?_⟩
  intro z hz
  have hzδ : z ∈ ball x δ := ball_subset_ball (by linarith) hz
  apply hcongr z g q (hp z hzδ)
  filter_upwards [(isOpen_ball.mem_nhds hz)] with w hw
  exact hqeq w hw

end ComplexGeometry
