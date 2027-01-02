module

import ComplexGeometry.Surface.Intersection.Index.PositiveOrthogonal
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# The determinant inequality for two line bundles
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

omit [ConnectedSpace M] in
/-- Subtract the parallel component after multiplying by the square
of the reference line. Both coefficients are integers. -/
theorem orthogonal_part (A : LineCocycle E M μ) (L : LineCocycle E M ι)
    (d : finrank ℂ E = 2) :
    let D := ((A.power (A.intersectionNumber d L)).homLine (L.power (A.intersectionNumber d A)))
    A.intersectionNumber d D = 0 ∧
      D.intersectionNumber d D = A.intersectionNumber d A *
        (A.intersectionNumber d A * L.intersectionNumber d L - (A.intersectionNumber d L) ^ 2) := by
  dsimp only
  simp only [intersectionNumber_homLine_left, intersectionNumber_power_left,
    intersectionNumber_homLine_right, intersectionNumber_power_right, intersectionNumber_comm d L A]
  constructor <;> ring

/-- The surface index inequality, with an explicit witness for the
remaining cohomology comparison. No effectiveness of either line
is required. -/
theorem index_inequality_or_excess (hx : algebraicDimension E M = 2)
    (ha : 0 < A.intersectionNumber d A) (L : LineCocycle E M ι) :
    A.intersectionNumber d A * L.intersectionNumber d L ≤ (A.intersectionNumber d L) ^ 2 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  obtain ⟨ho,hs⟩ := orthogonal_part A L d
  rcases orthogonal_nonpos_or_excess hx ha ho with h | he
  · rw [hs] at h
    exact Or.inl (sub_nonpos.mp (nonpos_of_mul_nonpos_right h ha))
  exact Or.inr he

end ComplexGeometry.LineCocycle
