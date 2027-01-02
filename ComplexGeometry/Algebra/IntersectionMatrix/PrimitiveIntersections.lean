module

import ComplexGeometry.Algebra.IntersectionMatrix.IntegralIntersection
public import ComplexGeometry.Algebra.IntersectionMatrix.PrimitiveWeights
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Intersections of nonnegative combinations on a connected support
-/

@[expose] public noncomputable section

open Function Matrix SimpleGraph

namespace ComplexGeometry

namespace IntersectionMatrix

variable {I : Type*} [Fintype I] {Q : Matrix I I ℤ} {w : I → ℕ}
  (hs : Q.IsSymm) (hw : ∀ i, 0 < w i) (hk : Q *ᵥ (fun i ↦ (w i : ℤ)) = 0)
  (ho : ∀ i j, i ≠ j → 0 ≤ Q i j) {G : SimpleGraph I} (hc : G.Connected)
  (ha : ∀ i j, G.Adj i j → 0 < Q i j)

include hw hk in
theorem primitive_mulVec [Nonempty I] :
    Q *ᵥ (fun i ↦ (primitive w i : ℤ)) = 0 := by
  have hn : (↑(Finset.univ.gcd w) : ℤ) ≠ 0 := by exact_mod_cast (gcd_pos hw).ne'
  have he : (↑(Finset.univ.gcd w) : ℤ) • (fun i ↦ (primitive w i : ℤ)) =
      (fun i ↦ (w i : ℤ)) := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,← Nat.cast_mul,gcd_mul_primitive]
  rw [← he,mulVec_smul] at hk
  exact (smul_eq_zero.mp hk).resolve_left hn

include hs hw hk ho hc ha

theorem nat_eq_gcd_mul {a : I → ℕ}
    (h : (fun i ↦ (a i : ℤ)) ⬝ᵥ Q *ᵥ (fun i ↦ (a i : ℤ)) = 0) :
    ∀ i, a i = Finset.univ.gcd a * primitive w i := by
  apply eq_gcd_mul_primitive hw
  intro i j
  exact_mod_cast int_proportional hs hw hk ho hc ha h i j

theorem nat_mulVec_eq_zero_iff (a : I → ℕ) :
    Q *ᵥ (fun i ↦ (a i : ℤ)) = 0 ↔ ∀ i, a i = Finset.univ.gcd a * primitive w i := by
  constructor
  · intro h
    apply nat_eq_gcd_mul hs hw hk ho hc ha
    rw [h,dotProduct_zero]
  · intro h
    let := hc.nonempty
    have he : (fun i ↦ (a i : ℤ)) =
        (↑(Finset.univ.gcd a) : ℤ) • (fun i ↦ (primitive w i : ℤ)) := by
      funext i
      simp only [Pi.smul_apply,smul_eq_mul,← Nat.cast_mul,h i]
    rw [he,mulVec_smul,primitive_mulVec hw hk,smul_zero]

/-- A proper nonzero subvector of the primitive vector has strictly
positive intersection with the complementary subvector. -/
theorem primitive_split_pos {u v : I → ℕ}
    (he : u + v = primitive w) (hu : u ≠ 0) (hv : v ≠ 0) :
    0 < (fun i ↦ (v i : ℤ)) ⬝ᵥ Q *ᵥ (fun i ↦ (u i : ℤ)) := by
  let := hc.nonempty
  have hsum : (fun i ↦ (u i : ℤ)) + (fun i ↦ (v i : ℤ)) =
      (fun i ↦ (primitive w i : ℤ)) := by
    funext i
    change (u i : ℤ) + v i = _
    rw [← Nat.cast_add,← he,Pi.add_apply]
  have hz := primitive_mulVec hw hk
  rw [← hsum,mulVec_add] at hz
  rw [eq_neg_of_add_eq_zero_left hz,dotProduct_neg,neg_pos]
  apply (int_nonpos hs hw hk ho _).lt_of_ne
  intro hf
  have hm := nat_eq_gcd_mul hs hw hk ho hc ha hf
  have hp : 0 < Finset.univ.gcd v := Nat.pos_of_ne_zero fun h ↦
    hv (funext fun j ↦ by rw [hm j,h,zero_mul]; rfl)
  apply hu
  funext i
  have hi : u i + v i = primitive w i := congrFun he i
  have hle : primitive w i ≤ v i := by
    rw [hm i]
    exact Nat.le_mul_of_pos_left _ hp
  exact Nat.eq_zero_of_le_zero (by omega)

omit hc ha in
/-- Every decomposition of the full vector has nonnegative intersection. -/
theorem split_nonneg {u v : I → ℕ} (he : u + v = w) :
    0 ≤ (fun i ↦ (v i : ℤ)) ⬝ᵥ Q *ᵥ (fun i ↦ (u i : ℤ)) := by
  have hsum : (fun i ↦ (u i : ℤ)) + (fun i ↦ (v i : ℤ)) =
      (fun i ↦ (w i : ℤ)) := by
    funext i
    change (u i : ℤ) + v i = _
    rw [← Nat.cast_add,← he,Pi.add_apply]
  have hz := hk
  rw [← hsum,mulVec_add] at hz
  rw [eq_neg_of_add_eq_zero_left hz,dotProduct_neg,neg_nonneg]
  exact int_nonpos hs hw hk ho _

end IntersectionMatrix

end ComplexGeometry
