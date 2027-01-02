module

import ComplexGeometry.Algebra.AlternatingForm.ThreeSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Testing dependence on the three cyclic products
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {K U W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W] {F : U →ₗ[K] U →ₗ[K] W} (e : Basis (Fin 3) K U)

/-- Three cyclic products suffice to detect a nonzero decomposable kernel. -/
theorem exists_pair_of_dependent_cyclic_products (h : F.IsAlt)
    (hd : ¬ LinearIndependent K ![F (e 0) (e 1), F (e 1) (e 2), F (e 2) (e 0)]) :
    ∃ v : Fin 2 → U, LinearIndependent K v ∧ F (v 0) (v 1) = 0 := by
  obtain ⟨c,hc,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine exists_pair_of_three_product_relation e h (c 0) (c 1) (c 2) ?_ ?_
  · fin_cases j
    · exact .inl hj
    · exact .inr (.inl hj)
    · exact .inr (.inr hj)
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,← add_assoc] at hc
    exact hc

include e in
theorem exists_pair_of_products_in_submodule (h : F.IsAlt)
    (S : Submodule K W) [FiniteDimensional K S] (hd : finrank K S < 3)
    (hs : ∀ x y, F x y ∈ S) :
    ∃ v : Fin 2 → U, LinearIndependent K v ∧ F (v 0) (v 1) = 0 := by
  apply exists_pair_of_dependent_cyclic_products e h
  intro hi
  let a : Fin 3 → S := ![⟨_,hs (e 0) (e 1)⟩,⟨_,hs (e 1) (e 2)⟩,⟨_,hs (e 2) (e 0)⟩]
  have he : S.subtype ∘ a = ![F (e 0) (e 1), F (e 1) (e 2), F (e 2) (e 0)] := by
    funext j
    fin_cases j <;> rfl
  rw [← he] at hi
  have hh : LinearIndependent K a := LinearIndependent.of_comp S.subtype hi
  exact hd.not_ge (by simpa using hh.fintype_card_le_finrank)

end ComplexGeometry
