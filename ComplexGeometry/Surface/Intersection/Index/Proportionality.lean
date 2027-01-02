module

import ComplexGeometry.Surface.Intersection.Index.Radical
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Intersection.Index.Determinant

/-!
# Equality in the index inequality and numerical proportionality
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

theorem proportional_or_excess_of_index_eq (hx : algebraicDimension E M = 2)
    (ha : 0 < A.intersectionNumber d A)
    (he : A.intersectionNumber d A * L.intersectionNumber d L = (A.intersectionNumber d L) ^ 2)
    (B : LineCocycle E M κ) :
    A.intersectionNumber d A * L.intersectionNumber d B =
      A.intersectionNumber d L * A.intersectionNumber d B ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  obtain ⟨ho,hs⟩ := orthogonal_part A L d
  rw [he,sub_self,mul_zero] at hs
  rcases orthogonal_radical_or_excess hx ha ho hs B with h | h
  · rw [intersectionNumber_homLine_left, intersectionNumber_power_left,
      intersectionNumber_power_left] at h
    exact Or.inl (sub_eq_zero.mp h)
  exact Or.inr h

/-- Testing on all point-indexed lines suffices for the converse,
regardless of the original choice of indices. -/
theorem index_eq_iff_or_excess (hx : algebraicDimension E M = 2)
    (ha : 0 < A.intersectionNumber d A) (L : LineCocycle E M ι) :
    (A.intersectionNumber d A * L.intersectionNumber d L = (A.intersectionNumber d L) ^ 2 ↔
      ∀ B : LineCocycle E M M, A.intersectionNumber d A * L.intersectionNumber d B =
      A.intersectionNumber d L * A.intersectionNumber d B) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases he : ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)
  · exact Or.inr he
  left
  constructor
  · exact fun h B ↦ (proportional_or_excess_of_index_eq hx ha h B).resolve_right he
  · intro h
    have hb := h L.centered
    rw [L.centeredIso.intersectionNumber_right, L.centeredIso.intersectionNumber_right] at hb
    rwa [sq]

end ComplexGeometry.LineCocycle
