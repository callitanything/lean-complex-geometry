module

import ComplexGeometry.Algebra.Lattice.Complex.ScaledPeriodPair
import ComplexGeometry.Analysis.Lattice.Weierstrass.LatticeInvariants
public import ComplexGeometry.Analysis.Lattice.Sum.InversePowers

/-!
# Recover a prescribed change of scale from the fourth and sixth sums
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry

variable {L M : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]
  [DiscreteTopology M] [IsZLattice ℝ M]

theorem mem_scaled_lattice_of_latticeSum {a : ℂ} (ha : a ≠ 0)
    (h₄ : a ^ 4 * latticeSum M 4 = latticeSum L 4)
    (h₆ : a ^ 6 * latticeSum M 6 = latticeSum L 6) (z : ℂ) :
    a * z ∈ M ↔ z ∈ L := by
  obtain ⟨P,hP⟩ := exists_scaled_periodPair L ha
  have he : M = P.lattice := by
    apply lattice_eq_of_latticeSum
    · rw [latticeSum_scale ha hP,← h₄,inv_mul_cancel_left₀ (pow_ne_zero 4 ha)]
    · rw [latticeSum_scale ha hP,← h₆,inv_mul_cancel_left₀ (pow_ne_zero 6 ha)]
  rw [he]
  exact hP z

theorem scaled_lattice_iff_latticeSum {a : ℂ} (ha : a ≠ 0) :
    (∀ z : ℂ, a * z ∈ M ↔ z ∈ L) ↔
      a ^ 4 * latticeSum M 4 = latticeSum L 4 ∧ a ^ 6 * latticeSum M 6 = latticeSum L 6 := by
  constructor
  · intro h
    rw [latticeSum_scale ha h,latticeSum_scale ha h,
      mul_inv_cancel_left₀ (pow_ne_zero 4 ha),mul_inv_cancel_left₀ (pow_ne_zero 6 ha)]
    exact ⟨rfl,rfl⟩
  exact fun h ↦ mem_scaled_lattice_of_latticeSum ha h.1 h.2

end ComplexGeometry
