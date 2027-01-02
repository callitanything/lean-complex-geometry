module

public import ComplexGeometry.AnalyticSet.Meridian.Kernel.HypersurfacePeriod
public import ComplexGeometry.Surface.Inoue.Period.LocalUpperPeriod
import ComplexGeometry.Topology.Betti.BettiCharacter
import ComplexGeometry.Topology.Connectedness.TraceConnected

/-!
# Extending the log-height character of a family across the boundary
-/

@[expose] public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {E I F B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace I]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace I Y]
  {C : ModelWithCorners ℂ E I} {U : Opens Y} [PathConnectedSpace Y]
  [LocallyPathConnectedSpace U] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ, ℂ) ∞ B] {π : C(U, B)}

namespace IsLocallyUpperFamily

variable (h : IsLocallyUpperFamily C π)
  (hd : IsSmoothHypersurfaceComplement C F U)

include h hd

/-- Extend across the smooth part first. The map from that ambient
space may be a composite of inclusions adding back higher codimension
strata. The result restricts to the original character on the full
open set. -/
theorem exists_extension [PathConnectedSpace U] {j : C(Y, X)} (hj : ExtendsPeriods j) :
    ∃ M : FirstHomology X →+ ℝ, HasPeriodPotential M ∧
      M.comp (FirstHomology.map (j.comp
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, Y)))) = h.logPeriod := by
  obtain ⟨N, hn, he⟩ := hd.exists_extension_logPeriod h.atlas
  obtain ⟨M, hm, hm'⟩ := hj N hn
  refine ⟨M, hm, ?_⟩
  let i : C(U, Y) := ⟨Subtype.val, continuous_subtypeVal⟩
  change M.comp (FirstHomology.map (j.comp i)) = h.atlas.logPeriod
  rw [← he, ← hm']
  exact AddMonoidHom.ext fun a ↦ congrArg M (FirstHomology.map_comp i j a)

theorem firstBettiNumber_pos_of_extension {j : C(Y, X)} (hj : ExtendsPeriods j) :
    0 < firstBettiNumber X := by
  have := hd.connectedTrace.pathConnected
  obtain ⟨M, _, he⟩ := h.exists_extension hd hj
  apply firstBettiNumber_pos_of_character (L := M)
  intro hz
  apply h.logPeriod_ne_zero
  rw [← he, hz]
  rfl

theorem firstBettiNumber_pos_of_smooth_complement : 0 < firstBettiNumber Y :=
  h.firstBettiNumber_pos_of_extension hd (ExtendsPeriods.id Y)

end IsLocallyUpperFamily

end ComplexGeometry
