module

import ComplexGeometry.Surface.Fibration.Divisor.NefCanonicalGenus
import ComplexGeometry.Surface.Intersection.CanonicalMovingDegree
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare

/-!
# Upper bounds for systems of canonical degree zero in the remaining fibered case
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
  (ha : algebraicDimension E M = 2)
  (h : (canonicalLine E M).IsNefOnCurves d)
  (hk : kodairaDimension E M = ⊥)
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [Nontrivial B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p)

include ha h hk hp hs

/-- A single surjection to a curve excludes the numerically trivial
canonical case. There is no hypothesis on the fixed divisor of the
linear system. -/
theorem canonical_intersection_pos_of_curve_map {ι : Type*} {L : LineCocycle E M ι}
    (hr : 1 < finrank ℂ L.sections) : 0 < (canonicalLine E M).intersectionNumber d L := by
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  exact canonical_intersection_pos_of_moving ha h hk hr
    (canonical_intersection_fiber_pos_of_nef_of_bot ha h hk hp hs b).ne'

theorem finrank_le_one_of_canonical_orthogonal_of_curve_map
    {ι : Type*} {L : LineCocycle E M ι} (hz : (canonicalLine E M).intersectionNumber d L = 0)
    (n : ℤ) : finrank ℂ (L.power n).sections ≤ 1 := by
  by_contra! hr
  have hn := canonical_intersection_pos_of_curve_map ha h hk hp hs hr
  rwa [intersectionNumber_power_right, hz, mul_zero, lt_self_iff_false] at hn

theorem finrank_canonical_twist_le_one_of_curve_map (hsq : canonicalSquare M d = 0)
    {ι : Type*} {L : LineCocycle E M ι} (hz : (canonicalLine E M).intersectionNumber d L = 0)
    (n m : ℤ) : finrank ℂ ((L.power n).tensor ((canonicalLine E M).power m)).sections ≤ 1 := by
  by_contra! hr
  have hn := canonical_intersection_pos_of_curve_map ha h hk hp hs hr
  rw [intersectionNumber_tensor_right, intersectionNumber_power_right, intersectionNumber_power_right,
    hz, show (canonicalLine E M).intersectionNumber d (canonicalLine E M) = 0 from hsq] at hn
  simp at hn

end ComplexGeometry
