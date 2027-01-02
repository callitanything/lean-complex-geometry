module

import ComplexGeometry.Algebra.AbelianGroup.TorsionSummand
public import Mathlib.GroupTheory.Torsion

/-!
# Torsion exponents in additive groups of rank one
-/

public section

namespace ComplexGeometry

theorem torsion_equiv_after_int {G F : Type*} [AddCommGroup G] [AddCommGroup F] [Finite F]
    (e : G ≃+ ℤ × F) : Nonempty (AddCommGroup.torsion G ≃+ F) :=
  torsion_equiv_finite_summand
    (e.trans ((AddEquiv.funUnique (Fin 1) ℤ).symm.prodCongr (AddEquiv.refl _)))

theorem no_equiv_of_torsion_exponent {G F A : Type*} [AddCommGroup G] [AddCommGroup F]
    [AddCommGroup A] [Finite F] [Finite A] (e : G ≃+ ℤ × F)
    {n : ℕ} {x : F} (hx : n • x ≠ 0) (ha : ∀ y : A, n • y = 0) :
    IsEmpty (G ≃+ ℤ × A) := by
  constructor
  intro f
  obtain ⟨i⟩ := torsion_equiv_after_int e
  obtain ⟨j⟩ := torsion_equiv_after_int f
  let g := i.symm.trans j
  apply hx
  apply g.injective
  rw [map_nsmul, ha, map_zero]

end ComplexGeometry
