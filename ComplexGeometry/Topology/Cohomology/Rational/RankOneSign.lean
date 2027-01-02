module

import ComplexGeometry.Topology.Cohomology.Rational.IntegralCoordinates
import ComplexGeometry.Topology.Cohomology.Rational.RationalHomeomorph
public import Mathlib.Algebra.Group.Int.Units
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback

/-!
# Return maps in one-dimensional rational cohomology
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.RationalCohomology

open Module

variable {X : Type} [TopologicalSpace X] {n : ℕ}
  [Module.Finite ℤ (IntegralHomology X n)]
  (q : RationalCohomology X n ≃ₗ[ℚ] ℚ)

theorem exists_integer_of_rank_one (f : C(X,X)) :
    ∃ a : ℤ, ∀ v, q (pullback f n v) = (a : ℚ) * q v := by
  classical
  obtain ⟨I,hI,b,hb⟩ := exists_basis_integral_pullback X n
  have hi : Fintype.card I = 1 :=
    (finrank_eq_card_basis b).symm.trans (q.finrank_eq.trans (finrank_self ℚ))
  obtain ⟨i,_⟩ := Fintype.card_eq_one_iff.mp hi
  obtain ⟨a,ha⟩ := hb f i i
  let c := q (pullback f n (q.symm 1))
  have hc (v : RationalCohomology X n) : pullback f n v = c • v := by
    have hv : v = q v • q.symm 1 := q.injective (by simp)
    apply q.injective
    calc
      _ = q (pullback f n (q v • q.symm 1)) := congrArg (q ∘ pullback f n) hv
      _ = _ := by simp [map_smul, c, mul_comm]
  rw [hc, map_smul, smul_apply, Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at ha
  exact ⟨a,fun v ↦ by rw [hc, map_smul, smul_eq_mul, ha]⟩

theorem exists_sign_of_rank_one (e : X ≃ₜ X) :
    ∃ a : ℚ, (a = 1 ∨ a = -1) ∧ ∀ v, q (pullback e.toContinuousMap n v) = a * q v := by
  obtain ⟨a,ha⟩ := exists_integer_of_rank_one q e.toContinuousMap
  obtain ⟨b,hb⟩ := exists_integer_of_rank_one q e.symm.toContinuousMap
  have h := ha (pullback e.symm.toContinuousMap n (q.symm 1))
  rw [← homeomorphPullback_symm_apply, ← homeomorphPullback_apply,
    LinearEquiv.apply_symm_apply, homeomorphPullback_symm_apply, hb,
    LinearEquiv.apply_symm_apply, mul_one] at h
  have hab : a * b = 1 := by exact_mod_cast h.symm
  exact ⟨a,by exact_mod_cast Int.eq_one_or_neg_one_of_mul_eq_one hab,ha⟩

end ComplexGeometry.RationalCohomology
