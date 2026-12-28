module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Testing the rank of a matrix by vanishing of minors

Both sets of indices can be empty. Repeating a row or a column is allowed
so that no size constraints on the index types are needed.
-/

public section

open Function Set Matrix Submodule Module

namespace ComplexGeometry

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
  {ι κ : Type*} {k : ℕ}

private theorem exists_independent_restriction (v : ι → E)
    (h : k ≤ finrank 𝕜 (span 𝕜 (range v))) :
    ∃ i : Fin k → ι, LinearIndependent 𝕜 (v ∘ i) := by
  obtain ⟨w,hw,_,hi⟩ := exists_fun_fin_finrank_span_eq 𝕜 (range v)
  choose j hj using hw
  refine ⟨j ∘ Fin.castLEEmb h,?_⟩
  have he : v ∘ (j ∘ Fin.castLEEmb h) = w ∘ Fin.castLEEmb h := funext fun i ↦ hj _
  rw [he]
  exact hi.comp _ (Fin.castLEEmb h).injective

variable [Finite ι] [Finite κ]

theorem le_rank_iff_exists_nonzero_minor (A : Matrix ι κ 𝕜) :
    k ≤ A.rank ↔ ∃ (r : Fin k → ι) (c : Fin k → κ), (A.submatrix r c).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := exists_independent_restriction (𝕜 := 𝕜) (k := k) A.col
      (by rwa [A.finrank_span_range_col])
    let B := A.submatrix id c
    have hb : B.rank = k := by
      rw [← B.finrank_span_range_col, finrank_span_eq_card (show LinearIndependent 𝕜 B.col
        from hc), Fintype.card_fin]
    obtain ⟨r,hr⟩ := exists_independent_restriction (𝕜 := 𝕜) (k := k) B.row
      (by rw [B.finrank_span_range_row, hb])
    refine ⟨r,c,?_⟩
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,
      ← Matrix.finrank_span_range_row]
    exact finrank_span_eq_card (show LinearIndependent 𝕜 (A.submatrix r c).row from hr)
  · rintro ⟨r,c,h⟩
    simpa only [rank_of_det_ne_zero h, Fintype.card_fin] using A.rank_submatrix_le r c

theorem rank_lt_iff_minors_zero (A : Matrix ι κ 𝕜) :
    A.rank < k ↔ ∀ (r : Fin k → ι) (c : Fin k → κ), (A.submatrix r c).det = 0 := by
  simp only [← not_le, le_rank_iff_exists_nonzero_minor, not_exists, not_ne_iff]

end ComplexGeometry
