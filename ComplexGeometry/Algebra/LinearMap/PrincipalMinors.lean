module

import ComplexGeometry.Algebra.LinearMap.SpanBaseChange
import ComplexGeometry.Algebra.LinearMap.Minors
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A minors criterion for a presentation over a principal ideal domain
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {R I J : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Finite I] [Finite J] {n : ℕ}

theorem le_rank_iff_exists_nonzero_minor_of_pid (A : Matrix I J R) :
    n ≤ A.rank ↔ ∃ (r : Fin n → I) (c : Fin n → J), (A.submatrix r c).det ≠ 0 := by
  let K := FractionRing R
  let f := algebraMap R K
  have h : (A.map f).rank = A.rank := by
    rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col (A := A)]
    exact finrank_span_coordinates (S := K) A.col
  rw [← h, le_rank_iff_exists_nonzero_minor]
  refine exists_congr fun r ↦ exists_congr fun c ↦ ?_
  change (f.mapMatrix (A.submatrix r c)).det ≠ 0 ↔ _
  rw [← RingHom.map_det, map_ne_zero_iff f (IsFractionRing.injective R K)]

end ComplexGeometry
