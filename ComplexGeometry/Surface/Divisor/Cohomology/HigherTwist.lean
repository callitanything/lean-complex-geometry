module

import ComplexGeometry.Sheaf.Cohomology.Connecting.SurjectiveQuotient
public import ComplexGeometry.Curve.Point.Kernel
public import ComplexGeometry.LineBundle.Cohomology.Basic
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
import ComplexGeometry.Surface.Divisor.Cohomology.CompactDivisorCohomology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# An effective twist preserves higher cohomology above the surface dimension
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {s t : L.sections}
variable (d : finrank ℂ E = 2) {κ : Type*} (B : LineCocycle E M κ)
  (hs : Dense {x | s.val x ≠ 0})

include d hs

theorem bijective_twist_cohomology (q : ℕ) (hq : 3 ≤ q) :
    Bijective (moduleCohomologyMap q (contractSection s B).moduleMap) := by
  have D := IsCompactDivisor.of_dense hs
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  have hS := shortExact_divisorSequence B hs
  constructor
  · apply injective_moduleCohomologyMap_succ hS p
    intro y
    exact ⟨0, (D.subsingleton_cohomology d B p (by omega)).elim _ y⟩
  · intro y
    exact (moduleCohomologyMap_exact hS (p + 1) y).mp
      ((D.subsingleton_cohomology d B (p + 1) (by omega)).elim _ _)

/-- No vanishing in the ambient space is assumed. -/
theorem nonempty_cohomology_tensor_equiv (q : ℕ) (hq : 3 ≤ q) :
    Nonempty (B.cohomology q ≃ₗ[ℂ] (B.tensor L).cohomology q) := by
  obtain ⟨e⟩ := (picardClass_eq_iff B (L.homLine (B.tensor L))).mp (by
    simp [homLine, picardClass_tensor, picardClass_dual, mul_left_comm, mul_comm])
  exact ⟨(moduleCohomologyEquiv q e.moduleIso).trans
    (LinearEquiv.ofBijective _ (bijective_twist_cohomology d (B.tensor L) hs q hq))⟩

end ComplexGeometry.LineCocycle
