module

import ComplexGeometry.Surface.Intersection.Index.Determinant
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# An isotropic line perpendicular to a positive one is numerically trivial
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {A : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
variable {κ : Type*} {B : LineCocycle E M κ}

private theorem exists_mul_gt_of_ne {z : ℤ} (hz : z ≠ 0) (c : ℤ) :
    ∃ t : ℤ, c < t * z := by
  refine ⟨(max 0 c + 1) * z, ?_⟩
  rw [mul_assoc, ← sq]
  have h : 1 ≤ z ^ 2 := by have := sq_pos_of_ne_zero hz; omega
  exact lt_of_lt_of_le (by omega : c < max 0 c + 1)
    (le_mul_of_one_le_right (by omega) h)

/-- Along any integral translate by an isotropic orthogonal class the
right hand side of the index inequality stays constant. -/
theorem orthogonal_radical_or_excess (hx : algebraicDimension E M = 2)
    (ha : 0 < A.intersectionNumber d A) (ho : A.intersectionNumber d L = 0)
    (hl : L.intersectionNumber d L = 0) (B : LineCocycle E M κ) :
    L.intersectionNumber d B = 0 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases hn : L.intersectionNumber d B = 0
  · exact Or.inl hn
  obtain ⟨t,ht⟩ := exists_mul_gt_of_ne
    (show 2 * A.intersectionNumber d A * L.intersectionNumber d B ≠ 0 from
      mul_ne_zero (by positivity) hn)
    ((A.intersectionNumber d B) ^ 2 - A.intersectionNumber d A * B.intersectionNumber d B)
  rcases index_inequality_or_excess hx ha ((L.power t).tensor B) with h | he
  · simp only [intersectionNumber_tensor_left, intersectionNumber_tensor_right,
      intersectionNumber_power_left, intersectionNumber_power_right,
      intersectionNumber_comm d B L, hl, ho, mul_zero, zero_add] at h
    exfalso
    linarith only [h,ht]
  exact Or.inr he

end ComplexGeometry.LineCocycle
