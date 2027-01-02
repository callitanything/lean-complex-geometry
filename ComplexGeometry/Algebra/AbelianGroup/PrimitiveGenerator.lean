module

import ComplexGeometry.Algebra.AbelianGroup.UnimodularPair
import ComplexGeometry.Algebra.AbelianGroup.PrimitivePair
public import ComplexGeometry.Algebra.AbelianGroup.IntegerBasisPair
import Mathlib.Tactic.SetLike

/-!
# Completing the primitive part of a nonzero element to an integral basis
-/

public section

open Function

namespace ComplexGeometry

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
  {g d d' z : G}

theorem exists_integerBasisPair_of_ne_zero (e : G ≃+ (ℤ × ℤ)) (hz : z ≠ 0) :
    ∃ (n : ℕ) (_ : 0 < n) (g d : G), n • g = z ∧ IsIntegerBasisPair g d := by
  have hne : (e z).1 ≠ 0 ∨ (e z).2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    apply e.injective
    exact Prod.ext (by simpa using h.1) (by simpa using h.2)
  obtain ⟨n, hn, u, v, s, t, ha, hb, huv⟩ := exists_primitive_integer_pair hne
  have hdet : u * s - v * (-t) = 1 := by
    simpa only [mul_neg, sub_neg_eq_add] using huv
  refine ⟨n, hn, e.symm (u, v), e.symm (-t, s), ?_, ?_⟩
  · apply e.injective
    rw [map_nsmul, AddEquiv.apply_symm_apply]
    apply Prod.ext
    · change (n : ℤ) * u = (e z).1
      exact ha.symm
    · change (n : ℤ) * v = (e z).2
      exact hb.symm
  · exact (IsIntegerBasisPair.map_iff e.symm.toAddMonoidHom e.symm.bijective).2
      (isIntegerBasisPair_of_det_one hdet)

end ComplexGeometry
