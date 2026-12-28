module

public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring.RingNF

/-!
# Distinct support points from weighted moments
-/

@[expose] public noncomputable section

open Matrix

namespace ComplexGeometry

variable {R : Type*} [CommRing R] [DecidableEq R]

/-- The square Hankel matrix of the moments of a finite weighted set. -/
def momentMatrix (s : Finset R) (w : R → R) (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦ ∑ y ∈ s, w y * y ^ (i.val + j.val)

private theorem momentMatrix_eq_mul (s : Finset R) (w : R → R)
    {n : ℕ} (e : Fin n ≃ ↥(s.filter (fun y ↦ w y ≠ 0))) (k : ℕ) :
    let V : Matrix (Fin n) (Fin k) R := Matrix.of fun i j ↦ (e i).val ^ j.val
    momentMatrix s w k = V.transpose * (diagonal (fun i ↦ w (e i)) * V) := by
  intro V
  ext i j
  rw [momentMatrix, Matrix.of_apply, ← Finset.sum_filter_of_ne (p := fun y ↦ w y ≠ 0)
    (fun _ _ hm ↦ left_ne_zero_of_mul hm), Finset.sum_subtype _ (fun _ ↦ Iff.rfl),
    ← e.sum_comp, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.diagonal_mul, Matrix.transpose_apply]
  simp only [V, Matrix.of_apply, pow_add]
  ring

variable [IsDomain R]

/-- Cancellation of lower moments is harmless even over the complex
numbers. The last nonzero leading determinant detects the support size. -/
theorem det_momentMatrix_card_ne_zero (s : Finset R) (w : R → R) :
    (momentMatrix s w (s.filter (fun y ↦ w y ≠ 0)).card).det ≠ 0 := by
  let t := s.filter (fun y ↦ w y ≠ 0)
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let v := fun i ↦ (e i).val
  have hv : (vandermonde v).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.mpr (Subtype.val_injective.comp e.injective)
  rw [momentMatrix_eq_mul s w e]
  change (transpose (vandermonde v) * (diagonal (w ∘ v) * vandermonde v)).det ≠ 0
  rw [det_mul, det_mul, det_transpose, det_diagonal]
  exact mul_ne_zero hv (mul_ne_zero (Finset.prod_ne_zero_iff.mpr
    fun i _ ↦ (Finset.mem_filter.mp (e i).property).2) hv)

theorem le_card_of_det_momentMatrix_ne_zero {s : Finset R} {w : R → R} {k : ℕ}
    (h : (momentMatrix s w k).det ≠ 0) : k ≤ (s.filter (fun y ↦ w y ≠ 0)).card := by
  let t := s.filter (fun y ↦ w y ≠ 0)
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  have hr := Matrix.rank_of_det_ne_zero h
  rw [momentMatrix_eq_mul s w e, Fintype.card_fin] at hr
  rw [← hr]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _ |>.trans
    (Fintype.card_fin _).le)

end ComplexGeometry
