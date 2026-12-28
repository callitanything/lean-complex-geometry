module

public import ComplexGeometry.Analysis.PowerResidue.PowerResidueRelations

/-!
# The residue formula at all regular values of a power
-/

@[expose] public noncomputable section

open Filter Set Metric Polynomial
open scoped Topology

namespace ComplexGeometry

theorem powerResidue_eq_sum_of_regular {m : ℕ} (hm : 0 < m) (f : ℂ → ℂ) {t : ℂ}
    (ht : ∀ z ∈ nthRootsFinset m t, (m : ℂ) * z ^ (m - 1) ≠ 0) :
    powerResidue m f t = ∑ z ∈ nthRootsFinset m t, f z / ((m : ℂ) * z ^ (m - 1)) := by
  by_cases h : t = 0
  · subst t
    have he : m = 1 := by
      have hz := ht 0 ((mem_nthRootsFinset hm _).mpr (zero_pow hm.ne'))
      by_contra hn
      exact hz (by rw [zero_pow (show m - 1 ≠ 0 by omega), mul_zero])
    subst m
    have hz : nthRootsFinset 1 (0 : ℂ) = {0} := by
      ext z
      rw [mem_nthRootsFinset zero_lt_one, pow_one, Finset.mem_singleton]
    simp [hz, powerResidue_zero]
  exact powerResidue_of_ne m f h

end ComplexGeometry
