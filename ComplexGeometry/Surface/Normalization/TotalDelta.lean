module

import ComplexGeometry.Surface.Normalization.DeltaInvariant
public import ComplexGeometry.AnalyticSet.Smooth.SmoothHypersurface
public import ComplexGeometry.Curve.Normalization.LocalDefect
public import ComplexGeometry.Surface.Resolution.SingularCurvePoints
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The total defect of a compact reduced curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicGerms LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X} {x : X} {b : B}

namespace IsCurveNormalization

variable (h : IsCurveNormalization E S i)

/-- Sum over the singular points, with values in the same group as the Euler characteristic. -/
def totalDelta : ℤ := ∑ᶠ x, (h.delta x : ℤ)

theorem totalDelta_nonneg : 0 ≤ h.totalDelta := finsum_nonneg fun _ ↦ Int.natCast_nonneg _

include h in
theorem compactSpace [CompactSpace X] : CompactSpace B :=
  ⟨by simpa using h.proper.isCompact_preimage isCompact_univ⟩

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space X] (d : finrank ℂ E = 2)
variable [T2Space B] [CompactSpace X] (ha : IsAnalyticHypersurface E S)

include d ha

theorem totalDelta_eq_sum :
    h.totalDelta = ∑ x ∈ (ha.finite_singular d).toFinset, (h.delta x : ℤ) := by
  apply finsum_eq_sum_of_support_subset
  intro x hx
  rw [Finset.mem_coe,Set.Finite.mem_toFinset,← h.delta_pos_iff d ha]
  exact Nat.pos_of_ne_zero (fun he ↦ hx (by simp [he]))

theorem totalDelta_eq_zero_iff :
    h.totalDelta = 0 ↔ IsSmoothHypersurface ℂ E S := by
  rw [h.totalDelta_eq_sum d ha]
  constructor
  · intro he
    refine ⟨h.range_eq ▸ h.proper.isClosedMap.isClosed_range,fun x hx ↦ ?_⟩
    apply (h.delta_eq_zero_iff d ha x).mp _ hx
    by_contra hn
    have hp : 0 < h.delta x := Nat.pos_of_ne_zero hn
    have hm := (ha.finite_singular d).mem_toFinset.mpr ((h.delta_pos_iff d ha x).mp hp)
    have hl := Finset.single_le_sum (f := fun y ↦ (h.delta y : ℤ)) (fun _ _ ↦ Int.natCast_nonneg _) hm
    omega
  · intro hs
    apply Finset.sum_eq_zero
    intro x _
    rw [(h.delta_eq_zero_iff d ha x).mpr (hs.slice x),Nat.cast_zero]

theorem totalDelta_pos_iff :
    0 < h.totalDelta ↔ ¬ IsSmoothHypersurface ℂ E S := by
  rw [← h.totalDelta_eq_zero_iff d ha]
  have := h.totalDelta_nonneg
  omega

end IsCurveNormalization

end ComplexGeometry
