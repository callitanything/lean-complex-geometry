module

import ComplexGeometry.Surface.AlgebraicDimension.DivisorSectionGrowth
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
import ComplexGeometry.LineBundle.Meromorphic.HomogeneousProducts
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf

/-!
# A quadratic lower estimate for twists by an effective divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {s t : L.sections}
variable (d : finrank ℂ E = 2) {κ : Type*} (B : LineCocycle E M κ)

/-- Use the partial Euler sum in degrees zero and one on the surface.
No comparison between its second cohomology and sections is needed. -/
theorem finrank_add_divisor_lower (hs : Dense {x | s.val x ≠ 0}) :
    2 * ((finrank ℂ B.sections : ℤ) - finrank ℂ (B.cohomology 1)) +
      L.intersectionNumber d L + 2 * B.intersectionNumber d L -
        (canonicalLine E M).intersectionNumber d L ≤
      2 * ((finrank ℂ (B.tensor L).sections : ℤ) - finrank ℂ ((B.tensor L).cohomology 1)) := by
  have hi := (IsCompactDivisor.of_dense hs).intersectionNumber_le_section_difference d (B.tensor L)
  obtain ⟨e⟩ := (picardClass_eq_iff (L.homLine (B.tensor L)) B).mp (by
    simp [homLine, picardClass_tensor, picardClass_dual, mul_left_comm, mul_comm])
  have he : finrank ℂ ((L.homLine (B.tensor L)).cohomology 1) =
      finrank ℂ (B.cohomology 1) := (moduleCohomologyEquiv 1 e.moduleIso).finrank_eq
  rw [he, e.finrank_eq, intersectionNumber_tensor_left] at hi
  have hg := arithmeticGenus_adjunction d hs
  omega

theorem finrank_twist_power_lower (hs : Dense {x | s.val x ≠ 0}) (n : ℕ) :
    L.intersectionNumber d L * (n : ℤ) ^ 2 +
      (2 * B.intersectionNumber d L - (canonicalLine E M).intersectionNumber d L) * n -
      2 * finrank ℂ (B.cohomology 1) ≤
      2 * (finrank ℂ (B.tensor (L.power n)).sections : ℤ) := by
  have hi := finrank_add_divisor_lower d B (dense_powSection hs n)
  rw [intersectionNumber_power_left, intersectionNumber_power_right,
    intersectionNumber_power_right, intersectionNumber_power_right] at hi
  linarith [Int.natCast_nonneg (finrank ℂ B.sections),
    Int.natCast_nonneg (finrank ℂ ((B.tensor (L.power n)).cohomology 1))]

end ComplexGeometry.LineCocycle
