module

public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.UpperDiagonal
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Commutators in the unipotent part of the triangular group
-/

public section

open scoped commutatorElement

namespace ComplexGeometry.UpperAffine

theorem commutator_eq {g h : UpperAffine} (hg : g ∈ diagonal.ker) (hh : h ∈ diagonal.ker) :
    ⁅g, h⁆ = shift 0 0 (g.s * h.b - h.s * g.b) := by
  obtain ⟨ha, hr⟩ := (mem_diagonal_ker _).mp hg
  obtain ⟨ha', hr'⟩ := (mem_diagonal_ker _).mp hh
  rw [commutatorElement_def, mul_assoc, ← mul_inv_rev, mul_inv_eq_iff_eq_mul]
  apply UpperAffine.ext <;> simp [ha, hr, ha', hr', shift] <;> ring

theorem commute_central {g : UpperAffine} (hg : g ∈ diagonal.ker) (t : ℂ) :
    Commute g (shift 0 0 t) := by
  obtain ⟨ha, hr⟩ := (mem_diagonal_ker _).mp hg
  apply UpperAffine.ext <;> simp [ha, hr, shift, add_comm]

theorem class_two {L : Subgroup UpperAffine} (h : L ≤ diagonal.ker)
    (x y : L) : Commute x ⁅x, y⁆ := by
  apply Subtype.ext
  change x.val * ⁅x.val, y.val⁆ = ⁅x.val, y.val⁆ * x.val
  rw [commutator_eq (h x.property) (h y.property)]
  exact commute_central (h x.property) _

end ComplexGeometry.UpperAffine
