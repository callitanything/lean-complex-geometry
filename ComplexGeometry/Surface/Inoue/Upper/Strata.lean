module

import ComplexGeometry.Surface.Inoue.Upper.Period.PeriodExtension
public import ComplexGeometry.AnalyticSet.Meridian.Kernel.HypersurfacePeriod
public import ComplexGeometry.Surface.Inoue.Upper.Family.Patch
import ComplexGeometry.Topology.Betti.BettiCharacter
import ComplexGeometry.Topology.Connectedness.TraceConnected

/-!
# Log-height periods across a hypersurface and two higher codimension strata

For a threefold the two earlier complements can remove points and then
the smooth part of a singular curve. The hypotheses are coordinate
conditions on the successive closed sets. Any one of them can be empty.
-/

public section

open Function Set TopologicalSpace Module
open scoped Manifold ContDiff

namespace ComplexGeometry.IsLocallyUpperFamily

variable {X E B : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [ConnectedSpace X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ, ℂ) ∞ B] {Y : Opens X} {Z : Opens Y} {U : Opens Z} {π : C(U, B)}
  {N₁ F₁ N₂ F₂ F : Type*}
  [NormedAddCommGroup N₁] [NormedSpace ℂ N₁] [FiniteDimensional ℂ N₁]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  [NormedAddCommGroup N₂] [NormedSpace ℂ N₂] [FiniteDimensional ℂ N₂]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (h : IsLocallyUpperFamily 𝓘(ℂ, E) π)
  (hd : IsSmoothHypersurfaceComplement 𝓘(ℂ, E) F U)
  (h₂ : IsComplexSubmanifoldComplement 𝓘(ℂ, E) N₂ F₂ Z) (hn₂ : 2 ≤ finrank ℂ N₂)
  (h₁ : IsComplexSubmanifoldComplement 𝓘(ℂ, E) N₁ F₁ Y) (hn₁ : 2 ≤ finrank ℂ N₁)

include h hd h₂ hn₂ h₁ hn₁

theorem exists_positive_period_of_strata :
    ∃ M : FirstHomology X →+ ℝ, M ≠ 0 ∧
      ∀ b : B, ∃ a : FirstHomology (π ⁻¹' {b}),
        0 < M (FirstHomology.map
          (⟨fun x ↦ x.val.val.val.val, continuous_subtypeVal.comp
            (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal))⟩ :
              C(π ⁻¹' {b}, X)) a) := by
  have := ChartedSpace.locallyPathConnectedSpace E X
  have : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  have : LocallyPathConnectedSpace Y := Y.isOpen.locallyPathConnectedSpace
  have : PathConnectedSpace Y := h₁.pathConnected hn₁
  have : LocallyPathConnectedSpace Z := Z.isOpen.locallyPathConnectedSpace
  have : PathConnectedSpace Z := h₂.pathConnected hn₂
  have : LocallyPathConnectedSpace U := U.isOpen.locallyPathConnectedSpace
  have : PathConnectedSpace U := hd.connectedTrace.pathConnected
  let j := (⟨Subtype.val, continuous_subtypeVal⟩ : C(Y, X)).comp
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(Z, Y))
  let k := j.comp (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, Z))
  have hj : ExtendsPeriods j := (h₁.extendsPeriods hn₁).comp (h₂.extendsPeriods hn₂)
  obtain ⟨M, _, he⟩ := h.exists_extension hd hj
  refine ⟨M, fun hm ↦ h.logPeriod_ne_zero ?_, fun b ↦ ?_⟩
  · rw [← he, hm]
    rfl
  let i : C(π ⁻¹' {b}, U) := ⟨Subtype.val, continuous_subtypeVal⟩
  obtain ⟨a, ha⟩ := h.logPeriod_positive_on_fiber b
  refine ⟨a, ?_⟩
  change 0 < M (FirstHomology.map (k.comp i) a)
  rw [FirstHomology.map_comp]
  rw [← he] at ha
  exact ha

theorem firstBettiNumber_pos_of_strata : 0 < firstBettiNumber X := by
  obtain ⟨_, hm, _⟩ := h.exists_positive_period_of_strata hd h₂ hn₂ h₁ hn₁
  exact firstBettiNumber_pos_of_character hm

end ComplexGeometry.IsLocallyUpperFamily
