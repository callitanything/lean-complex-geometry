module

import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
import ComplexGeometry.Surface.Inoue.Upper.AnalyticExtension
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.Surface.Inoue.Upper.Family.Patch
public import ComplexGeometry.Topology.Period.Cocycle.PeriodPotential
import ComplexGeometry.Topology.Betti.BettiCharacter

/-!
# Extending the log-height period from the full regular locus
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.IsLocallyUpperFamily

variable {E F X B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  (e : E ≃ₗ[ℂ] F × ℂ) {f : X → B}
  (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f) (hpr : IsProperMap f)
  (h : IsLocallyUpperFamily 𝓘(ℂ, E)
    (⟨tubeProjection hf.continuous (regularValueOpen e hf hpr), continuous_tubeProjection _ _⟩ :
      C(fiberTube hf.continuous (regularValueOpen e hf hpr), regularValueOpen e hf hpr)))

include h

/-- The local presentations are required only over regular values.
The critical fibers need no extra hypotheses. -/
theorem exists_positive_period_of_regular :
    ∃ M : FirstHomology X →+ ℝ, HasPeriodPotential M ∧ M ≠ 0 ∧
      ∀ b ∈ regularValueOpen e hf hpr, ∃ a : FirstHomology (f ⁻¹' {b}),
        0 < M (FirstHomology.map
          (⟨Subtype.val, continuous_subtypeVal⟩ : C(f ⁻¹' {b}, X)) a) := by
  have : Nonempty B := Nonempty.map f (inferInstance : Nonempty X)
  exact h.exists_positive_period_of_fibers hf
    (isDiscrete_compl_regularValueOpen_curve hf e hpr) (dense_regularValueOpen_curve hf e hpr).nonempty

theorem firstBettiNumber_pos_of_regular : 0 < firstBettiNumber X := by
  obtain ⟨_,_,hm,_⟩ := h.exists_positive_period_of_regular e hf hpr
  exact firstBettiNumber_pos_of_character hm

end ComplexGeometry.IsLocallyUpperFamily
