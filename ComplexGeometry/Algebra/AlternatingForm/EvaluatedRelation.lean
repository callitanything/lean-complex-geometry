module

import ComplexGeometry.Algebra.AlternatingForm.CyclicProducts
import ComplexGeometry.Algebra.LinearMap.DescendDependence
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# An independent pair from a relation on all evaluations
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {K U W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W] {F : U →ₗ[K] U →ₗ[K] W} (e : Basis (Fin 3) K U)
  {A T : Type*} [AddCommGroup A] [Module K A]

theorem exists_pair_of_evaluated_three_product_relation (h : F.IsAlt)
    (ev : T → Dual K W) (hs : ∀ w, (∀ t, ev t w = 0) → w = 0)
    (a b c : A) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (he : ∀ t, ev t (F (e 0) (e 1)) • a + ev t (F (e 1) (e 2)) • b +
      ev t (F (e 2) (e 0)) • c = 0) :
    ∃ v : Fin 2 → U, LinearIndependent K v ∧ F (v 0) (v 1) = 0 := by
  apply exists_pair_of_dependent_cyclic_products e h
  refine not_linearIndependent_of_evaluated_relation ev hs ![a,b,c] ?_ ?_
  · rcases hn with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · intro t
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,← add_assoc]
    exact he t

end ComplexGeometry
