module

import ComplexGeometry.Analysis.Lattice.Weierstrass.PGerm
public import ComplexGeometry.Analysis.Lattice.Sum.InversePowers
import ComplexGeometry.Algebra.Lattice.Complex.LatticePeriodPair

/-!
# Two inverse power sums determine the full lattice
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry

variable {L M : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]
  [DiscreteTopology M] [IsZLattice ℝ M]

/-- Equality of the two inverse power sums in fixed coordinates recovers
the lattice as a subset of the plane. -/
theorem lattice_eq_of_latticeSum (h₄ : latticeSum L 4 = latticeSum M 4)
    (h₆ : latticeSum L 6 = latticeSum M 6) : L = M := by
  obtain ⟨P,rfl⟩ := exists_periodPair L
  obtain ⟨Q,rfl⟩ := exists_periodPair M
  apply lattice_eq_of_invariants
  · exact congrArg (fun z : ℂ ↦ 60 * z) h₄
  · exact congrArg (fun z : ℂ ↦ 140 * z) h₆

theorem lattice_eq_iff_latticeSum : L = M ↔
    latticeSum L 4 = latticeSum M 4 ∧ latticeSum L 6 = latticeSum M 6 :=
  ⟨fun h ↦ by rw [h]; exact ⟨rfl,rfl⟩,fun h ↦ lattice_eq_of_latticeSum h.1 h.2⟩

end ComplexGeometry
