module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Tactic.Ring

/-!
# The primitive positive vector on an integral ray
-/

@[expose] public noncomputable section

namespace ComplexGeometry

namespace IntersectionMatrix

variable {I : Type*} [Fintype I] {w : I → ℕ} (hw : ∀ i, 0 < w i)

/-- Divide the multiplicities by their greatest common divisor. -/
def primitive (w : I → ℕ) (i : I) : ℕ := w i / Finset.univ.gcd w

theorem gcd_mul_primitive (w : I → ℕ) (i : I) :
    Finset.univ.gcd w * primitive w i = w i := by
  rw [primitive,Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))]

include hw

theorem primitive_pos (i : I) : 0 < primitive w i := by
  by_contra! he
  have h := gcd_mul_primitive w i
  rw [Nat.eq_zero_of_le_zero he,mul_zero] at h
  exact (hw i).ne h

theorem gcd_pos [Nonempty I] : 0 < Finset.univ.gcd w := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (Finset.mem_univ i)) (hw i)

theorem gcd_primitive [Nonempty I] : Finset.univ.gcd (primitive w) = 1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact Finset.gcd_div_eq_one (Finset.mem_univ i) (hw i).ne'

theorem eq_gcd_mul_primitive {a : I → ℕ} (h : ∀ i j, a i * w j = a j * w i) (i : I) :
    a i = Finset.univ.gcd a * primitive w i := by
  have := (show Nonempty I from ⟨i⟩)
  have he : (Finset.univ.gcd fun j ↦ a i * w j) =
      Finset.univ.gcd fun j ↦ w i * a j :=
    Finset.gcd_congr rfl fun j _ ↦ (h i j).trans (mul_comm _ _)
  rw [Finset.gcd_mul_left,Finset.gcd_mul_left] at he
  apply Nat.eq_of_mul_eq_mul_right (gcd_pos hw)
  rw [mul_assoc,mul_comm (primitive w i),gcd_mul_primitive,mul_comm (Finset.univ.gcd a)]
  simpa using he

theorem exists_int_mul_primitive [Nonempty I] {a : I → ℤ}
    (h : ∀ i j, a i * (w j : ℤ) = a j * (w i : ℤ)) :
    ∃ k : ℤ, ∀ i, a i = k * (primitive w i : ℤ) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have habs : ∀ i j, (a i).natAbs * w j = (a j).natAbs * w i := by
    intro j k
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs (h j k)
  have hd : (primitive w i : ℤ) ∣ a i := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,eq_gcd_mul_primitive hw habs i]
    exact dvd_mul_left _ _
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,fun j ↦ ?_⟩
  have hi : (w i : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (hw i).ne'
  apply mul_right_cancel₀ hi
  rw [h j i,hk,← gcd_mul_primitive w j,← gcd_mul_primitive w i]
  push_cast
  ring

end IntersectionMatrix

end ComplexGeometry
