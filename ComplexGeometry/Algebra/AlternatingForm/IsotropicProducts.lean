module

import ComplexGeometry.Algebra.AlternatingForm.IsotropicDimension
import ComplexGeometry.Algebra.AlternatingForm.CyclicProducts
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Dependence of three cyclic products in a small nondegenerate space
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {K U W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W] {F : U →ₗ[K] U →ₗ[K] W}
  {B : LinearMap.BilinForm K W}

/-- Each pair of cyclic products shares a factor. Reversing a product
when necessary puts that factor in the two middle positions. -/
theorem cyclic_products_orthogonal (h : F.IsAlt)
    (hz : ∀ x y z, B (F x y) (F y z) = 0) (x y z : U) (i j : Fin 3) :
    B (![F x y,F y z,F z x] i) (![F x y,F y z,F z x] j) = 0 := by
  have hs (a b : U) : B (F a b) (F a b) = 0 := by
    have he := hz a b a
    rw [← h.neg a b, map_neg, neg_eq_zero] at he
    exact he
  have hr (a b c : U) : B (F b c) (F a b) = 0 := by
    have he := hz c b a
    rw [← h.neg b c, ← h.neg a b, map_neg, map_neg, LinearMap.neg_apply, neg_neg] at he
    exact he
  fin_cases i <;> fin_cases j <;> first | apply hs | apply hz | apply hr

theorem exists_pair_of_isotropic_cyclic_products [FiniteDimensional K W]
    (e : Basis (Fin 3) K U) (h : F.IsAlt) (hb : B.Nondegenerate)
    (hz : ∀ x y z, B (F x y) (F y z) = 0) (hd : finrank K W ≤ 5) :
    ∃ v : Fin 2 → U, LinearIndependent K v ∧ F (v 0) (v 1) = 0 := by
  apply exists_pair_of_dependent_cyclic_products e h
  intro hi
  have he := twice_card_le_finrank_of_pairwise_zero hb
    (cyclic_products_orthogonal h hz (e 0) (e 1) (e 2)) hi
  rw [Fintype.card_fin] at he
  omega

end ComplexGeometry
