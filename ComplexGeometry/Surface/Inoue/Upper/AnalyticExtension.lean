module

import ComplexGeometry.AnalyticSet.Period.AnalyticExtension
import ComplexGeometry.Fibration.Connected.FiberTrace
public import ComplexGeometry.AnalyticSet.Complement.AnalyticComplement
public import ComplexGeometry.Surface.Inoue.Upper.Family.Patch
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import ComplexGeometry.Topology.Period.Cocycle.PeriodPotential
import ComplexGeometry.Surface.Inoue.Upper.Period.RestrictionPeriod
import ComplexGeometry.Topology.Betti.BettiCharacter

/-!
# Log-height periods across singular fibers

No stratification of the discriminant or of its inverse image is needed.
The positivity conclusion concerns the original level sets in the ambient
space, even though the covering presentations live over the open set.
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.IsLocallyUpperFamily

variable {E F X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ, ℂ) ∞ B]

theorem exists_positive_period_of_analytic_complement {U : Opens X} {π : C(U, B)}
    (h : IsLocallyUpperFamily 𝓘(ℂ, E) π) (ha : IsAnalyticComplement E F U)
    (hn : (U : Set X).Nonempty) :
    ∃ M : FirstHomology X →+ ℝ, HasPeriodPotential M ∧ M ≠ 0 ∧
      ∀ b : B, ∃ a : FirstHomology (π ⁻¹' {b}),
        0 < M (FirstHomology.map (⟨fun x ↦ x.val.val, continuous_subtypeVal.comp
          continuous_subtypeVal⟩ : C(π ⁻¹' {b}, X)) a) := by
  have : PathConnectedSpace U := ha.pathConnected hn
  obtain ⟨M, hp, he⟩ := ha.exists_extension_logPeriod h.atlas
  let j : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  change M.comp (FirstHomology.map j) = h.logPeriod at he
  refine ⟨M, hp, fun hm ↦ h.logPeriod_ne_zero ?_, fun b ↦ ?_⟩
  · rw [← he, hm]
    rfl
  obtain ⟨a, hpos⟩ := h.logPeriod_positive_on_fiber b
  let i : C(π ⁻¹' {b}, U) := ⟨Subtype.val, continuous_subtypeVal⟩
  refine ⟨a, ?_⟩
  change 0 < M (FirstHomology.map (j.comp i) a)
  rw [FirstHomology.map_comp]
  rw [← he] at hpos
  exact hpos

variable [FiniteDimensional ℂ E] {f : X → B}
  (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ f) {V : Opens B}
  (h : IsLocallyUpperFamily 𝓘(ℂ, E)
    (⟨tubeProjection hf.continuous V, continuous_tubeProjection _ _⟩ :
      C(fiberTube hf.continuous V, V)))
  (hd : IsDiscrete (V : Set B)ᶜ) (hn : (V : Set B).Nonempty)

include h hd hn

/-- A single extended character is positive on a cycle from each
fiber over the chosen nonempty open set. -/
theorem exists_positive_period_of_fibers :
    ∃ M : FirstHomology X →+ ℝ, HasPeriodPotential M ∧ M ≠ 0 ∧
      ∀ b ∈ V, ∃ a : FirstHomology (f ⁻¹' {b}),
        0 < M (FirstHomology.map
          (⟨Subtype.val, continuous_subtypeVal⟩ : C(f ⁻¹' {b}, X)) a) := by
  let π : C(fiberTube hf.continuous V, V) :=
    ⟨tubeProjection hf.continuous V, continuous_tubeProjection _ _⟩
  obtain ⟨x, _⟩ := h.surjective hn.to_subtype.some
  obtain ⟨M, hp, hm, he⟩ := h.exists_positive_period_of_analytic_complement
    (isAnalyticComplement_fiberTube hf hd) ⟨x.val, x.property⟩
  refine ⟨M, hp, hm, fun b hb ↦ ?_⟩
  let c : V := ⟨b, hb⟩
  obtain ⟨a, ha⟩ := he c
  let k : C(π ⁻¹' {c}, f ⁻¹' {b}) :=
    ⟨fun y ↦ ⟨y.val.val, congrArg Subtype.val (show π y.val = c from y.property)⟩,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  refine ⟨FirstHomology.map k a, ?_⟩
  rw [← FirstHomology.map_comp]
  exact ha

theorem firstBettiNumber_pos_of_fibers : 0 < firstBettiNumber X := by
  obtain ⟨_, _, hm, _⟩ := h.exists_positive_period_of_fibers hf hd hn
  exact firstBettiNumber_pos_of_character hm

end ComplexGeometry.IsLocallyUpperFamily
