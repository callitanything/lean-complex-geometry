module

public import ComplexGeometry.Algebra.AbelianGroup.IntegerBasisPair
public import Mathlib.Tactic.Ring

/-!
# Uniqueness of a primitive generator on a positive ray
-/

public section

open Function

namespace ComplexGeometry

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
  {g d d' z : G}

theorem IsIntegerBasisPair.dvd_of_nsmul_eq (h : IsIntegerBasisPair g d)
    {n m : ℕ} (he : n • g = m • z) : m ∣ n := by
  obtain ⟨a, b, hab⟩ := h.exists_coords z
  have hc : (n : ℤ) • g + (0 : ℤ) • d =
      ((m : ℤ) * a) • g + ((m : ℤ) * b) • d := by
    calc
      _ = n • g := by simp
      _ = m • z := he
      _ = ((m : ℤ) * a) • g + ((m : ℤ) * b) • d := by
        rw [← hab]
        simp only [mul_zsmul, ← natCast_zsmul, zsmul_add]
  have hn := (h.eq_coords hc).1
  apply Int.natCast_dvd_natCast.mp
  exact ⟨a, hn⟩

theorem IsIntegerBasisPair.eq_of_positive_multiple (h : IsIntegerBasisPair g d)
    (k : IsIntegerBasisPair z d') {n m : ℕ} (hn : 0 < n)
    (he : n • g = m • z) : n = m ∧ g = z := by
  have hmn : m ∣ n := h.dvd_of_nsmul_eq he
  have hnm : n ∣ m := k.dvd_of_nsmul_eq he.symm
  have hnm' : n = m := Nat.dvd_antisymm hnm hmn
  subst m
  obtain ⟨a, b, hab⟩ := h.exists_coords z
  have hc : (n : ℤ) • g + (0 : ℤ) • d =
      ((n : ℤ) * a) • g + ((n : ℤ) * b) • d := by
    calc
      _ = n • g := by simp
      _ = n • z := he
      _ = ((n : ℤ) * a) • g + ((n : ℤ) * b) • d := by
        rw [← hab]
        simp only [mul_zsmul, ← natCast_zsmul, zsmul_add]
  obtain ⟨ha, hb⟩ := h.eq_coords hc
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha' : a = 1 := by
    apply mul_left_cancel₀ hn0
    simpa using ha.symm
  have hb' : b = 0 := by
    apply mul_left_cancel₀ hn0
    simpa using hb.symm
  constructor
  · rfl
  · simpa [ha', hb'] using hab

end ComplexGeometry
