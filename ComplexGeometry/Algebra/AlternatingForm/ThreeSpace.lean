module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Tactic.Module

/-!
# Relations between the three products of an alternating bilinear map
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {K U W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W] {F : U →ₗ[K] U →ₗ[K] W} (e : Basis (Fin 3) K U)

theorem alternating_three_product (h : F.IsAlt) {a : K} (ha : a ≠ 0) (b c : K) :
    F (a • e 0 - b • e 2) (e 1 - (c / a) • e 2) =
      a • F (e 0) (e 1) + b • F (e 1) (e 2) + c • F (e 2) (e 0) := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    h.self_eq_zero, smul_zero, sub_zero, smul_smul, div_mul_cancel₀ _ ha]
  rw [← h.neg (e 2) (e 0), ← h.neg (e 1) (e 2), smul_neg, smul_neg]
  module

theorem exists_pair_of_three_product_relation (h : F.IsAlt)
    (a b c : K) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (he : a • F (e 0) (e 1) + b • F (e 1) (e 2) + c • F (e 2) (e 0) = 0) :
    ∃ v : Fin 2 → U, LinearIndependent K v ∧ F (v 0) (v 1) = 0 := by
  by_cases ha : a = 0
  · subst a
    simp only [ne_eq,not_true_eq_false,false_or] at hn
    refine ⟨![c • e 0 - b • e 1, e 2],linearIndependent_fin2.mpr ⟨e.ne_zero 2,?_⟩,?_⟩
    · intro t ht
      rcases hn with hb | hc
      · have := congrArg (e.coord 1) ht
        simp [Basis.coord_apply,hb] at this
      · have := congrArg (e.coord 0) ht
        simp [Basis.coord_apply] at this
        exact hc this.symm
    · apply h.eq_iff.mpr
      simp only [zero_smul,zero_add] at he
      change F (e 2) (c • e 0 - b • e 1) = 0
      rw [map_sub,map_smul,map_smul,← h.neg (e 1) (e 2),smul_neg,sub_neg_eq_add,add_comm,he]
  refine ⟨![a • e 0 - b • e 2,e 1 - (c / a) • e 2],linearIndependent_fin2.mpr ⟨?_,?_⟩,
    (alternating_three_product e h ha b c).trans he⟩
  · intro hz
    have := congrArg (e.coord 1) hz
    simp [Basis.coord_apply] at this
  · intro t ht
    have := congrArg (e.coord 0) ht
    simp [Basis.coord_apply] at this
    exact ha this.symm

end ComplexGeometry
