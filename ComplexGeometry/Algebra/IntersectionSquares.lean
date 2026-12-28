module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# The quadratic form of a symmetric matrix with a positive vector in its kernel
-/

@[expose] public noncomputable section

open Function Matrix SimpleGraph

namespace ComplexGeometry

namespace IntersectionMatrix

variable {I R : Type*} [Fintype I] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {Q : Matrix I I R} {w : I → R} (hs : Q.IsSymm) (hw : ∀ i, 0 < w i)
  (hk : Q *ᵥ w = 0) (ho : ∀ i j, i ≠ j → 0 ≤ Q i j)

omit [IsStrictOrderedRing R] in
include hs hw hk in
theorem sum_sq (x : I → R) :
    ∑ i, ∑ j, Q i j * w i * w j * (x i / w i - x j / w j) ^ 2 =
      -(2 * (x ⬝ᵥ Q *ᵥ x)) := by
  let f := fun i j ↦ Q i j * w j * (w i * (x i / w i) ^ 2)
  have hzero : ∑ i, ∑ j, f i j = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have he : ∑ j, Q i j * w j = 0 := congrFun hk i
    simp only [f,← Finset.sum_mul,he,zero_mul]
  have hterm (i j : I) :
      Q i j * w i * w j * (x i / w i - x j / w j) ^ 2 =
        (f i j + f j i) - 2 * (x i * (Q i j * x j)) := by
    have hi := (hw i).ne'
    have hj := (hw j).ne'
    dsimp only [f]
    rw [hs.apply i j]
    field_simp
    ring
  have hswap : ∑ i, ∑ j, f j i = 0 := by rw [Finset.sum_comm,hzero]
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    hzero,hswap,add_zero,zero_sub]
  rfl

omit [Fintype I] in
include hw ho in
theorem term_nonneg (x : I → R) (i j : I) :
    0 ≤ Q i j * w i * w j * (x i / w i - x j / w j) ^ 2 := by
  by_cases h : i = j
  · simp [h]
  exact mul_nonneg (mul_nonneg (mul_nonneg (ho i j h) (hw i).le) (hw j).le) (sq_nonneg _)

include hs hw hk ho in
theorem nonpos (x : I → R) : x ⬝ᵥ Q *ᵥ x ≤ 0 := by
  have h := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ Finset.sum_nonneg
    (s := Finset.univ) fun j _ ↦ term_nonneg hw ho x i j
  rw [sum_sq hs hw hk] at h
  linarith

end IntersectionMatrix

end ComplexGeometry
