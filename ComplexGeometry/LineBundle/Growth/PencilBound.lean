module

import ComplexGeometry.Divisor.Structure.SectionIncrement
import ComplexGeometry.Algebra.Polynomial.GrowthOnSupport
public import ComplexGeometry.LineBundle.Section.Operations

/-!
# A pencil without base points bounds the growth of the complete systems
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {s t : L.sections}

/-- Two sections with no common zero force at most linear growth.
The denominator is required to be nonzero on a dense set, allowing
the ambient manifold to have several connected components. -/
theorem finrank_power_bound_of_disjoint (hs : Dense {x | s.val x ≠ 0})
    (ht : ∀ x, s.val x = 0 → t.val x ≠ 0) :
    ∃ C : ℕ, ∀ m : ℕ, finrank ℂ (L.power m).sections ≤ C * (m + 1) := by
  let C := finrank ℂ (L.power 0).sections +
    finrank ℂ (moduleCohomology (divisorStructureModule s) 0)
  refine ⟨C, fun m ↦ ?_⟩
  induction m with
  | zero => simp [C]
  | succ m ih =>
    refine (finrank_power_succ_le hs ht m).trans ?_
    rw [Nat.mul_succ]
    exact Nat.add_le_add ih (Nat.le_add_left _ _)

/-- The lower bound only needs to hold at a fixed sequence of multiples. -/
theorem exists_common_zero_of_quadratic_growth (hs : Dense {x | s.val x ≠ 0})
    {D : ℕ} (h : ∀ n : ℕ, (n + 1) ^ 2 ≤ finrank ℂ (L.power (D * n : ℕ)).sections)
    (t : L.sections) : ∃ x, s.val x = 0 ∧ t.val x = 0 := by
  by_contra! ht
  obtain ⟨C, hC⟩ := finrank_power_bound_of_disjoint (t := t) hs ht
  have h' : 2 ≤ 1 := exponent_le_of_growth (d := D) (C := C)
    fun n ↦ (h n).trans (by simpa only [pow_one] using hC (D * n))
  omega

end ComplexGeometry.LineCocycle
