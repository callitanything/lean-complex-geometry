module

import ComplexGeometry.Algebra.IntersectionMatrix.IntersectionSquares
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# The null space for a connected family of curves
-/

@[expose] public noncomputable section

open Function Matrix SimpleGraph

namespace ComplexGeometry

namespace IntersectionMatrix

variable {I R : Type*} [Fintype I] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {Q : Matrix I I R} {w : I → R} (hs : Q.IsSymm) (hw : ∀ i, 0 < w i)
  (hk : Q *ᵥ w = 0) (ho : ∀ i j, i ≠ j → 0 ≤ Q i j)
  {G : SimpleGraph I} (hc : G.Connected) (ha : ∀ i j, G.Adj i j → 0 < Q i j)

include hs hw hk ho hc ha

/-- Equality propagates along every path in the graph. -/
theorem ratio_eq_of_eq_zero {x : I → R} (hx : x ⬝ᵥ Q *ᵥ x = 0) (i j : I) :
    x i / w i = x j / w j := by
  have hz := sum_sq hs hw hk x
  rw [hx,mul_zero,neg_zero] at hz
  have hadj (a b : I) (h : G.Adj a b) : x a / w a = x b / w b := by
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg
      fun j _ ↦ term_nonneg hw ho x i j)).mp hz a (Finset.mem_univ a)
    have hf := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      term_nonneg hw ho x a j)).mp he b (Finset.mem_univ b)
    apply sub_eq_zero.mp
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hf).resolve_left
      (mul_pos (mul_pos (ha a b h) (hw a)) (hw b)).ne')
  have hp := (reachable_iff_reflTransGen ..).mp (hc.preconnected i j)
  induction hp with
  | refl => rfl
  | tail _ h ih => exact ih.trans (hadj _ _ h)

theorem eq_zero_iff_smul (x : I → R) :
    x ⬝ᵥ Q *ᵥ x = 0 ↔ ∃ r : R, x = r • w := by
  constructor
  · intro hx
    obtain ⟨j⟩ := hc.nonempty
    exact ⟨x j / w j,funext fun i ↦ (div_eq_iff (hw i).ne').mp
      (ratio_eq_of_eq_zero hs hw hk ho hc ha hx i j)⟩
  · rintro ⟨r,rfl⟩
    rw [mulVec_smul,hk,smul_zero,dotProduct_zero]

theorem mulVec_eq_zero_iff (x : I → R) :
    Q *ᵥ x = 0 ↔ ∃ r : R, x = r • w := by
  constructor
  · intro h
    exact (eq_zero_iff_smul hs hw hk ho hc ha x).mp (by rw [h,dotProduct_zero])
  · rintro ⟨r,rfl⟩
    rw [mulVec_smul,hk,smul_zero]

theorem neg_of_ne_zero_of_zero_coordinate {x : I → R} (hx : x ≠ 0) {i : I} (hi : x i = 0) :
    x ⬝ᵥ Q *ᵥ x < 0 := by
  apply (nonpos hs hw hk ho x).lt_of_ne
  intro h
  obtain ⟨r,rfl⟩ := (eq_zero_iff_smul hs hw hk ho hc ha x).mp h
  have hr : r = 0 := (mul_eq_zero.mp hi).resolve_right (hw i).ne'
  exact hx (by rw [hr,zero_smul])

end IntersectionMatrix

end ComplexGeometry
