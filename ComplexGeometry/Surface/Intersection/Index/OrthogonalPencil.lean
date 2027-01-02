module

import ComplexGeometry.Surface.Intersection.NegativePower
import ComplexGeometry.Surface.Intersection.BoundedDegree
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.AlgebraicDimension.ThreeTermFormula

/-!
# The sign on the orthogonal complement of a moving line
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

theorem exists_excess_of_bounded_sections (ha : algebraicDimension E M = 2)
    (d : finrank ℂ E = 2) (hp : 0 < L.intersectionNumber d L)
    {C : ℕ} (hC : ∀ n : ℕ, finrank ℂ (L.power n).sections ≤ C)
    {D : ℕ} (hD : ∀ n : ℕ,
      finrank ℂ ((L.power n).homLine (canonicalLine E M)).sections ≤ D) :
    ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  let c := (1 - finrank ℂ (holomorphicCohomology E M 1) + finrank ℂ (holomorphicCohomology E M 2) : ℤ)
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((canonicalLine E M).intersectionNumber d L)
    (2 * ((C : ℤ) + D - c)))
  have h₁ := le_mul_of_one_le_right (Int.natCast_nonneg n) hp
  have h₂ := le_mul_of_one_le_right (Int.natCast_nonneg n)
    (show 1 ≤ (n : ℤ) * L.intersectionNumber d L -
      (canonicalLine E M).intersectionNumber d L by omega)
  apply exists_centered_second_excess (L := L.power n)
  have hr := surfaceRiemannRoch_three_terms_of_algebraicDimension_two d ha (L.power n)
  rw [intersectionNumber_power_left, intersectionNumber_power_right, intersectionNumber_power_right,
    ← mul_sub] at hr
  have hu := hC n
  have hv := hD n
  unfold c at hn
  omega

/-- All multiples have bounded degree against the same moving system,
as do the canonical twists of their inverses. -/
theorem exists_excess_of_orthogonal_pencil (ha : algebraicDimension E M = 2)
    {ν : Type} {H : LineCocycle E M ν} {s t : H.sections} (hs : s ≠ 0)
    (hf : (commonZeros s t).Finite) (hh : 0 < H.intersectionNumber d H)
    (ho : H.intersectionNumber d L = 0) (hp : 0 < L.intersectionNumber d L) :
    ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  obtain ⟨C,hC⟩ := exists_finrank_bound_of_intersection_le d hs hf hh 0
  obtain ⟨D,hD⟩ := exists_finrank_bound_of_intersection_le d hs hf hh
    (H.intersectionNumber d (canonicalLine E M))
  refine exists_excess_of_bounded_sections ha d hp (C := C) ?_ (D := D) ?_
  · exact fun n ↦ hC (L.power n) (by rw [intersectionNumber_power_right, ho, mul_zero])
  · intro n
    apply hD
    rw [intersectionNumber_homLine_right, intersectionNumber_power_right, ho, mul_zero, sub_zero]

end ComplexGeometry.LineCocycle
