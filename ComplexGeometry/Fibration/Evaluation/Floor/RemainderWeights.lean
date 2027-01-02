module

import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Rat.Floor

/-!
# Remaining multiplicities of a vertical divisor

At a multiple clearing the local denominator, subtracting the whole
fibers gives zero on precisely the components attaining the minimum.
-/

@[expose] public section

namespace ComplexGeometry.LineCocycle

variable {J : Type*} (m a : J → ℕ) (k r : ℕ)

def remainderWeights : J → ℕ := (fun j ↦ k * a j) - (fun j ↦ r * m j)

theorem remainderWeights_add (hle : ∀ j, r * m j ≤ k * a j) (j : J) :
    remainderWeights m a k r j + r * m j = k * a j := by
  exact Nat.sub_add_cancel (hle j)

theorem remainderWeights_eq_zero_iff {q : ℚ} (hk : 0 < k)
    (hr : (r : ℚ) = k * q) (hle : ∀ j, r * m j ≤ k * a j) (j : J) :
    remainderWeights m a k r j = 0 ↔ (a j : ℚ) = q * m j := by
  have hkq : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have hadd := remainderWeights_add m a k r hle j
  constructor
  · intro hz
    have he : (r : ℚ) * m j = k * (a j : ℚ) := by
      exact_mod_cast (by simpa [hz] using hadd)
    rw [hr] at he
    nlinarith
  · intro he
    have he' : (r : ℚ) * m j = k * (a j : ℚ) := by
      rw [hr, he]
      ring
    have hn : r * m j = k * a j := by exact_mod_cast he'
    change k * a j - r * m j = 0
    omega

theorem exists_remainderWeights_eq_zero [Fintype J] [Nonempty J]
    (hm : ∀ j, 0 < m j) {q : ℚ}
    (hq : q = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (a j : ℚ) / m j))
    (hr : (r : ℚ) = k * q) :
    ∃ j, remainderWeights m a k r j = 0 := by
  obtain ⟨j, hj, hjq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j ↦ (a j : ℚ) / m j)
  refine ⟨j, ?_⟩
  have hmj : (m j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hm j).ne'
  have he : (r : ℚ) * m j = k * (a j : ℚ) := by
    rw [hr, hq, hjq]
    field_simp
  have hn : r * m j = k * a j := by exact_mod_cast he
  change k * a j - r * m j = 0
  omega

end ComplexGeometry.LineCocycle
