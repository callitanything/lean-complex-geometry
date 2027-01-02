module

import ComplexGeometry.Manifold.Flow.Estimate.VelocityPeriodBound
public import Mathlib.Topology.Maps.Proper.Basic
public import ComplexGeometry.Manifold.Flow.Local.HolomorphicTrajectory
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Uniform control of nonzero return times near a compact set
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold Metric
open scoped ContDiff Manifold Topology NNReal

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [T2Space X]
  {V : X → E}

/-- The field may have zeros on the compact set. The lower bound applies
to all trajectories starting at nearby nonstationary points. -/
theorem exists_return_bound_of_isCompact {S : Set X} (hS : IsCompact S)
    (h : ∀ a ∈ S, IsHolomorphicVectorFieldAt V a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ᶠ x in 𝓝 a, ∀ γ : ℂ → X, IsHolomorphicTrajectory V γ →
      γ 0 = x → V x ≠ 0 → ∀ z : ℂ, z ≠ 0 → γ z = x → δ ≤ ‖z‖ := by
  let P (δ : ℝ) (x : X) := ∀ γ : ℂ → X, IsHolomorphicTrajectory V γ →
    γ 0 = x → V x ≠ 0 → ∀ z : ℂ, z ≠ 0 → γ z = x → δ ≤ ‖z‖
  have hm {d D : ℝ} {a : X} (he : d ≤ D) (hh : ∀ᶠ x in 𝓝 a, P D x) :
      ∀ᶠ x in 𝓝 a, P d x :=
    hh.mono fun _ hu γ hg h₀ hv z hz heq ↦ he.trans (hu γ hg h₀ hv z hz heq)
  refine hS.induction_on (p := fun A ↦ ∃ d, 0 < d ∧ ∀ a ∈ A, ∀ᶠ x in 𝓝 a, P d x) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,fun _ hx ↦ False.elim hx⟩
  · rintro A B hAB ⟨d,hd,ht⟩
    exact ⟨d,hd,fun a ha ↦ ht a (hAB ha)⟩
  · rintro A B ⟨d,hd,ha⟩ ⟨e,he,hb⟩
    exact ⟨min d e,lt_min hd he,fun a h' ↦ h'.elim
      (fun g ↦ hm (min_le_left _ _) (ha a g)) (fun g ↦ hm (min_le_right _ _) (hb a g))⟩
  · intro a ha
    obtain ⟨d,hd,hi⟩ := (h a ha).exists_return_bound
    exact ⟨{b | ∀ᶠ x in 𝓝 b, P d x},mem_nhdsWithin_of_mem_nhds hi.eventually_nhds,
      d,hd,fun _ hb ↦ hb⟩

theorem exists_return_bound_of_proper {B : Type*} [TopologicalSpace B]
    {p : X → B} (hp : IsProperMap p) (b : B)
    (h : ∀ a, p a = b → IsHolomorphicVectorFieldAt V a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ c in 𝓝 b, ∀ x, p x = c → ∀ γ : ℂ → X,
      IsHolomorphicTrajectory V γ → γ 0 = x → V x ≠ 0 →
      ∀ z : ℂ, z ≠ 0 → γ z = x → δ ≤ ‖z‖ := by
  obtain ⟨δ,hδ,ht⟩ := exists_return_bound_of_isCompact
    (hp.isCompact_preimage (isCompact_singleton (x := b))) h
  exact ⟨δ,hδ,hp.isClosedMap.eventually_nhds_fiber b ht⟩

end ComplexGeometry
