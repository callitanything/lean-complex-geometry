module

import ComplexGeometry.Algebra.IntersectionMatrix.IntersectionKernel
public import ComplexGeometry.Algebra.IntersectionMatrix.PrimitiveWeights
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import ComplexGeometry.Algebra.IntersectionMatrix.IntersectionSquares

/-!
# Integer coefficients in the null space of a connected intersection matrix
-/

@[expose] public noncomputable section

open Function Matrix SimpleGraph

namespace ComplexGeometry

namespace IntersectionMatrix

variable {I : Type*} [Fintype I] {Q : Matrix I I ℤ} {w : I → ℕ}
  (hs : Q.IsSymm) (hw : ∀ i, 0 < w i) (hk : Q *ᵥ (fun i ↦ (w i : ℤ)) = 0)
  (ho : ∀ i j, i ≠ j → 0 ≤ Q i j) {G : SimpleGraph I} (hc : G.Connected)
  (ha : ∀ i j, G.Adj i j → 0 < Q i j)

section Cast

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
include hk in
theorem cast_mulVec :
    (Q.map (Int.cast : ℤ → R)) *ᵥ (fun i ↦ (w i : R)) = 0 := by
  funext i
  have hi : ∑ j, Q i j * (w j : ℤ) = 0 := congrFun hk i
  change ∑ j, (Q i j : R) * (w j : R) = 0
  simpa using congrArg (Int.cast : ℤ → R) hi

include hs hw hk ho hc ha in
theorem cast_eq_zero_iff (x : I → R) :
    x ⬝ᵥ (Q.map (Int.cast : ℤ → R)) *ᵥ x = 0 ↔
      ∃ r : R, ∀ i, x i = r * (w i : R) := by
  have hp (i : I) : 0 < (w i : R) := by exact_mod_cast hw i
  have hn (i j : I) (h : i ≠ j) : 0 ≤ (Q i j : R) := by exact_mod_cast ho i j h
  have he (i j : I) (h : G.Adj i j) : 0 < (Q i j : R) := by exact_mod_cast ha i j h
  rw [eq_zero_iff_smul (Q := Q.map (Int.cast : ℤ → R)) (IsSymm.ext (fun i j ↦ congrArg (Int.cast : ℤ → R) (hs.apply i j)))
    hp (cast_mulVec hk R) hn hc he]
  exact exists_congr fun _ ↦ funext_iff

end Cast

include hs hw hk ho

theorem int_nonpos (x : I → ℤ) : x ⬝ᵥ Q *ᵥ x ≤ 0 := by
  have hp (i : I) : 0 < (w i : ℚ) := by exact_mod_cast hw i
  have hn (i j : I) (h : i ≠ j) : 0 ≤ (Q i j : ℚ) := by exact_mod_cast ho i j h
  have h := nonpos (Q := Q.map (Int.cast : ℤ → ℚ)) (IsSymm.ext (fun i j ↦ congrArg (Int.cast : ℤ → ℚ) (hs.apply i j)))
    hp (cast_mulVec hk ℚ) hn (fun i ↦ (x i : ℚ))
  simp only [dotProduct,mulVec,Matrix.map_apply] at h ⊢
  exact_mod_cast h

include hc ha

theorem int_proportional {x : I → ℤ} (h : x ⬝ᵥ Q *ᵥ x = 0) :
    ∀ i j, x i * (w j : ℤ) = x j * (w i : ℤ) := by
  have hz : (fun i ↦ (x i : ℚ)) ⬝ᵥ Q.map (Int.cast : ℤ → ℚ) *ᵥ (fun i ↦ (x i : ℚ)) = 0 := by
    simp only [dotProduct,mulVec,Matrix.map_apply] at h ⊢
    exact_mod_cast h
  obtain ⟨r,hr⟩ := (cast_eq_zero_iff hs hw hk ho hc ha ℚ _).mp hz
  intro i j
  have he : (x i : ℚ) * w j = (x j : ℚ) * w i := by rw [hr i,hr j]; ring
  exact_mod_cast he

theorem int_eq_zero_iff (x : I → ℤ) :
    x ⬝ᵥ Q *ᵥ x = 0 ↔ ∃ k : ℤ, ∀ i, x i = k * (primitive w i : ℤ) := by
  let := hc.nonempty
  constructor
  · exact fun hx ↦ exists_int_mul_primitive hw (int_proportional hs hw hk ho hc ha hx)
  rintro ⟨k,hk'⟩
  have he : (↑(Finset.univ.gcd w) : ℤ) • x = k • (fun i ↦ (w i : ℤ)) := by
    funext i
    change (↑(Finset.univ.gcd w) : ℤ) * x i = k * (w i : ℤ)
    rw [hk',mul_left_comm,← Nat.cast_mul,gcd_mul_primitive]
  have hz : (↑(Finset.univ.gcd w) : ℤ) • (Q *ᵥ x) = 0 := by
    rw [← mulVec_smul,he,mulVec_smul,hk,smul_zero]
  have hn : (↑(Finset.univ.gcd w) : ℤ) ≠ 0 := by exact_mod_cast (gcd_pos hw).ne'
  rw [(smul_eq_zero.mp hz).resolve_left hn,dotProduct_zero]

end IntersectionMatrix

end ComplexGeometry
