module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic.FieldSimp

/-!
# Integral part of a minimum of multiplicity ratios

An integer comparison avoids rounding the ratios before scaling.
-/

@[expose] public noncomputable section

namespace ComplexGeometry

variable {J : Type*} [Fintype J] [Nonempty J]
  (m a : J → ℕ) (k : ℕ)

/-- Largest common order allowed downstairs. -/
def fibreFloor : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ k * a j / m j)

variable {m}

theorem le_fibreFloor_iff (hm : ∀ j, 0 < m j) {r : ℕ} :
    r ≤ fibreFloor m a k ↔ ∀ j, r * m j ≤ k * a j := by
  simp only [fibreFloor, Finset.le_inf'_iff, Finset.mem_univ, true_implies]
  exact forall_congr' (fun j ↦ Nat.le_div_iff_mul_le (hm j))

theorem fibreFloor_exists_lt_succ (hm : ∀ j, 0 < m j) :
    ∃ j, k * a j < (fibreFloor m a k + 1) * m j := by
  by_contra h
  push Not at h
  have hh : fibreFloor m a k + 1 ≤ fibreFloor m a k :=
    (le_fibreFloor_iff a k hm).mpr (fun j ↦ h j)
  omega

theorem fibreFloor_eq_floor (hm : ∀ j, 0 < m j) :
    fibreFloor m a k =
      ⌊(k : ℚ) * Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (a j : ℚ) / m j)⌋₊ := by
  let q : ℚ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (a j : ℚ) / m j)
  have hq (j : J) : q ≤ (a j : ℚ) / m j := Finset.inf'_le _ (Finset.mem_univ j)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ (a j : ℚ) / m j)
  change fibreFloor m a k = ⌊(k : ℚ) * q⌋₊
  apply Nat.le_antisymm
  · have h : fibreFloor m a k ≤ k * a j / m j :=
      (Nat.le_div_iff_mul_le (hm j)).mpr ((le_fibreFloor_iff a k hm).mp le_rfl j)
    have he : ⌊(k : ℚ) * q⌋₊ = k * a j / m j := by
      rw [show q = (a j : ℚ) / m j from hj]
      simpa only [← mul_div_assoc, ← Nat.cast_mul] using Rat.natFloor_natCast_div_natCast (k * a j) (m j)
    exact he.symm ▸ h
  · apply Finset.le_inf'
    intro i hi
    have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg _
    have hh := Nat.floor_mono (mul_le_mul_of_nonneg_left (hq i) hk)
    simpa only [← mul_div_assoc, ← Nat.cast_mul, Rat.natFloor_natCast_div_natCast] using hh

end ComplexGeometry
