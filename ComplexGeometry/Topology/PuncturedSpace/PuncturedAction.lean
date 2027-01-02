module

import ComplexGeometry.Topology.PuncturedSpace.TrappingLevel
import ComplexGeometry.Topology.PuncturedSpace.TrappingSphere
import ComplexGeometry.Topology.GroupAction.Proper.CompactRepresentatives
import ComplexGeometry.Topology.PuncturedSpace.PuncturedShell
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Connected.PathConnected

/-!
# The cyclic subgroup of a punctured-space action

The action is properly discontinuous away from zero. If its elements
extend across zero, an element maps the closed unit ball strictly inside
the open ball. A compact shell then represents every cyclic orbit.
-/

public section

open Function Set Module Metric

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [MulAction G {x : E // x ≠ 0}]
  [ProperlyDiscontinuousSMul G {x : E // x ≠ 0}]

theorem exists_trapping_element [Infinite G] (hd : 2 ≤ finrank ℝ E)
    (he : ∀ g : G, ∃ A : E ≃ₜ E, A 0 = 0 ∧ ∀ x : {x : E // x ≠ 0}, A x.val = (g • x).val) :
    ∃ g : G, ∀ x : {x : E // x ≠ 0}, ‖x.val‖ ≤ 1 → ‖(g • x).val‖ < 1 := by
  let S := {x : {x : E // x ≠ 0} | ‖x.val‖ = 1}
  have hS : IsCompact S := isCompact_punctured_sphere
  have hf : {g : G | ((g • ·) '' S ∩ S).Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image hS hS
  obtain ⟨g, hg⟩ := hf.exists_notMem
  obtain ⟨A, h₀, hA⟩ := he g
  have hs (x : E) (hx : ‖x‖ = 1) : ‖A x‖ ≠ 1 := by
    let v : {x : E // x ≠ 0} := ⟨x, by intro e; simp [e] at hx⟩
    intro h
    apply hg
    exact ⟨g • v, ⟨v, hx, rfl⟩, (congrArg norm (hA v)).symm.trans h⟩
  rcases mapsTo_ball_or_inverse_of_disjoint_sphere hd A h₀ hs with h | h
  · refine ⟨g, fun x hx ↦ ?_⟩
    rw [← hA]
    exact mem_ball_zero_iff.mp (h (mem_closedBall_zero_iff.mpr hx))
  · refine ⟨g⁻¹, fun x hx ↦ ?_⟩
    have hi : A.symm x.val = (g⁻¹ • x).val := A.symm_apply_eq.mpr (by rw [hA, smul_inv_smul])
    rw [← hi]
    exact mem_ball_zero_iff.mp (h (mem_closedBall_zero_iff.mpr hx))

variable [Nontrivial E] [PathConnectedSpace {x : E // x ≠ 0}]
  [ContinuousConstSMul G {x : E // x ≠ 0}]

/-- A trapping element has infinite order, and its powers have finite
index in the original group. -/
theorem finiteIndex_zpowers_of_trapping {g : G} (A : E ≃ₜ E) (h₀ : A 0 = 0)
    (hA : ∀ x : {x : E // x ≠ 0}, A x.val = (g • x).val)
    (hg : ∀ x : {x : E // x ≠ 0}, ‖x.val‖ ≤ 1 → ‖(g • x).val‖ < 1) :
    ¬IsOfFinOrder g ∧ (Subgroup.zpowers g).FiniteIndex ∧
      ∀ x : {x : E // x ≠ 0}, ∃ n : ℤ, ‖(g ^ n • x).val‖ ≤ 1 ∧
        1 ≤ ‖A.symm (g ^ n • x).val‖ := by
  obtain ⟨v, hv⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 from zero_le_one)
  let w : {x : E // x ≠ 0} := ⟨v, by intro e; simp [e] at hv⟩
  obtain ⟨hinf, ho⟩ := orbit_crosses_trapping_level
    (r := fun x : {x : E // x ≠ 0} ↦ ‖x.val‖) continuous_subtypeVal.norm
    isCompact_punctured_sphere ⟨w, hv⟩ hg
  have hrep (x : {x : E // x ≠ 0}) :
      ∃ n : ℤ, ‖(g ^ n • x).val‖ ≤ 1 ∧ 1 ≤ ‖A.symm (g ^ n • x).val‖ := by
    obtain ⟨n, h₁, h₂⟩ := ho x
    refine ⟨n, h₁, ?_⟩
    have hi : A.symm (g ^ n • x).val = (g ^ (n - 1) • x).val := by
      apply A.symm_apply_eq.mpr
      have hz := (zpow_add g 1 (n - 1)).symm
      rw [zpow_one, show 1 + (n - 1) = n by omega] at hz
      rw [hA, ← mul_smul, hz]
    rw [hi]
    exact h₂
  refine ⟨hinf, finiteIndex_of_compact_orbit_representatives _ w
    (isCompact_punctured_shell A h₀) ?_, hrep⟩
  intro a
  obtain ⟨n, hn⟩ := hrep (a • w)
  exact ⟨g ^ n, ⟨n, rfl⟩, hn⟩

end ComplexGeometry
