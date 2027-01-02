module

import ComplexGeometry.Surface.Intersection.Adjoint.FreePencil
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Surface.Intersection.Adjoint.Sections

/-!
# Moving pencils from an isotropic line of negative canonical degree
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
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
  (ha : algebraicDimension E M = 2) (h : L.IsNefOnCurves d)
  (hz : L.intersectionNumber d L = 0)
  (hk : (canonicalLine E M).intersectionNumber d L < 0)

include ha h hz hk

theorem IsNefOnCurves.many_sections_of_isotropic_or_excess (t : ℕ) :
    (∃ m : ℕ, 0 < m ∧ t < finrank ℂ (L.power m).sections) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2 * ((t : ℤ) + finrank ℂ (holomorphicCohomology E M 1)))
  have hp : 0 < m := by omega
  have hl : 0 ≤ L.intersectionNumber d (L.power m) := by
    rw [intersectionNumber_power_right,hz,mul_zero]
  apply (h.many_sections_or_excess ha hk hl t ?_).imp_left (fun h ↦ ⟨m,hp,h⟩)
  rw [intersectionNumber_power_left, intersectionNumber_power_right,
    intersectionNumber_power_right,hz,mul_zero,mul_zero,zero_sub,← mul_neg]
  exact hm.trans_le (le_mul_of_one_le_right (Int.natCast_nonneg m) (by omega))

theorem IsNefOnCurves.exists_negative_pencil_of_isotropic_or_excess :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases h.many_sections_of_isotropic_or_excess ha hz hk 1 with ⟨m,hm,hl⟩ | he
  · apply (h.power m).exists_free_negative_pencil_or_excess ha _ _ hl
    · rw [intersectionNumber_power_left,intersectionNumber_power_right,hz,mul_zero,mul_zero]
    rw [intersectionNumber_power_right]
    exact mul_neg_of_pos_of_neg (by positivity) hk
  exact Or.inr he

end ComplexGeometry.LineCocycle
