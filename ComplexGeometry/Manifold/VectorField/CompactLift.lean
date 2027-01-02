module

import ComplexGeometry.Manifold.VectorField.ScalarLift
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.VectorField.ChartVelocity
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Manifold.VectorField.ContinuousVelocity

/-!
# A lift with strictly positive derivative along a compact set
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [FiniteDimensional ℂ E]
  {x : X} {f : X → ℂ} {U : Set X}

theorem exists_positive_scalar_lift {S : Set X} (hS : IsCompact S) (ho : IsOpen U) (hU : S ⊆ U)
    (hf : ∀ x ∈ S, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hd : ∀ x ∈ S, modelDifferential E ℂ f x ≠ 0) :
    ∃ (V : X → E) (ρ : X → ℝ), Continuous ρ ∧ (∀ y ∈ S, 0 < ρ y) ∧
      (∀ y, 0 ≤ ρ y) ∧ (∀ y, ContinuousAt (chartVelocity V y) y) ∧
      (∀ y, modelDifferential E ℂ f y (V y) = ρ y) ∧
      (∀ y, ρ y = 0 → V y = 0) ∧ (∀ y ∉ U, ∀ᶠ z in 𝓝 y, V z = 0) := by
  let P (S : Set X) := ∃ (V : X → E) (ρ : X → ℝ), Continuous ρ ∧ (∀ y ∈ S, 0 < ρ y) ∧
      (∀ y, 0 ≤ ρ y) ∧ (∀ y, ContinuousAt (chartVelocity V y) y) ∧
      (∀ y, modelDifferential E ℂ f y (V y) = ρ y) ∧
      (∀ y, ρ y = 0 → V y = 0) ∧ (∀ y ∉ U, ∀ᶠ z in 𝓝 y, V z = 0)
  refine hS.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨0,0,continuous_const,fun y hy ↦ hy.elim,fun _ ↦ le_rfl,
      fun _ ↦ continuousAt_chartVelocity_zero (Eventually.of_forall fun _ ↦ rfl),
      fun y ↦ by simp,fun _ _ ↦ rfl,fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl⟩
  · rintro s t hst ⟨V,ρ,hρ,hp,hr⟩
    exact ⟨V,ρ,hρ,fun _ hy ↦ hp _ (hst hy),hr⟩
  · rintro s t ⟨V,ρ,hρ,hp,hn,hv,he,hz,hs⟩ ⟨W,σ,hσ,hq,hn',hw,he',hz',hs'⟩
    refine ⟨V + W,ρ + σ,hρ.add hσ,?_,fun y ↦ add_nonneg (hn y) (hn' y),
      fun y ↦ continuousAt_chartVelocity_add (hv y) (hw y),?_,?_,?_⟩
    · rintro y (hy | hy)
      · exact add_pos_of_pos_of_nonneg (hp y hy) (hn' y)
      · exact add_pos_of_nonneg_of_pos (hn y) (hq y hy)
    · intro y
      rw [Pi.add_apply,map_add,he,he',Pi.add_apply,Complex.ofReal_add]
    · intro y hy
      obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (hn y) (hn' y)).mp hy
      rw [Pi.add_apply,hz y h₁,hz' y h₂,zero_add]
    · intro y hy
      filter_upwards [hs y hy,hs' y hy] with z h₁ h₂
      rw [Pi.add_apply,h₁,h₂,zero_add]
  · intro x hx
    obtain ⟨V,ρ,hρ,hx',hr⟩ := exists_nonnegative_scalar_lift (hf x hx) (hd x hx)
      (ho.mem_nhds (hU hx))
    exact ⟨{y | 0 < ρ y},mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const hρ).mem_nhds (show (0 : ℝ) < ρ x by rw [hx']; norm_num)),
      V,ρ,hρ,fun _ h ↦ h,hr⟩

end ComplexGeometry
