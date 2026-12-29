module

public import ComplexGeometry.Algebra.Period.RationalAction
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Changes of rational basis in relations and pairings
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.PeriodKernel

open Module
open scoped ComplexConjugate

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℚ V]
  (x : Basis I ℚ V) (f : V →ₗ[ℚ] V)

/-- Rational columns used by the complex transformation of coefficients. -/
def columns (i j : I) : ℚ := x.repr (f (x j)) i

theorem columns_expansion (i : I) : (∑ j, columns x f j i • x j) = f (x i) :=
  x.sum_repr _

theorem columns_injective : Injective (columns x) := by
  intro f g h
  apply x.ext
  intro i
  exact (columns_expansion x f i).symm.trans (by rw [h,columns_expansion])

theorem transform_relation {W : Type*} [AddCommGroup W] [Module ℚ W] [Module ℂ W]
    (P : V →ₗ[ℚ] W) (z : I → ℂ) :
    (∑ i, transform (columns x f) z i • P (x i)) = ∑ i, z i • P (f (x i)) := by
  simp_rw [transform_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← columns_expansion x f i, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, mul_comm, mul_smul, Rat.cast_smul_eq_qsmul]

theorem columns_pairing {W : Type*} [AddCommGroup W] [Module ℚ W]
    (P : V →ₗ[ℚ] V →ₗ[ℚ] W) (q : W →ₗ[ℚ] ℚ) (i j : I) :
    (∑ k, ∑ l, columns x f k i * columns x f l j * q (P (x k) (x l))) =
      q (P (f (x i)) (f (x j))) := by
  rw [← columns_expansion x f i, ← columns_expansion x f j]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

end ComplexGeometry.PeriodKernel
