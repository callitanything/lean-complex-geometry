module

import ComplexGeometry.Surface.AlgebraicDimension.ThreeTermFormula
import ComplexGeometry.Surface.Intersection.MemberEstimate
import ComplexGeometry.Divisor.Multiplicity.UniformDivision
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# A cohomological test for a nonempty effective divisor of square zero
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
variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections}
variable {d : finrank ℂ E = 2} {μ : Type*} {A : LineCocycle E M μ}
  {u : A.sections}

private theorem large_twist {a : ℤ} (ha : 0 < a) (k c : ℤ) :
    ∃ m : ℕ, k < (m : ℤ) * a ∧ 0 < m * ((m : ℤ) * a - k) + 2 * c := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max k (-2 * c))
  have h₁ := le_mul_of_one_le_right (Int.natCast_nonneg m) ha
  have h₂ : 1 ≤ (m : ℤ) * a - k := by omega
  have := le_mul_of_one_le_right (Int.natCast_nonneg m) h₂
  exact ⟨m, by omega, by omega⟩

/-- Choose a single high power of the test line, then subtract enough
copies of the given effective divisor to kill all sections. -/
theorem exists_second_cohomology_of_orthogonal_divisor (ha : algebraicDimension E M = 2)
    (g : A.IsNefOnCurves d) (hp : 0 < A.intersectionNumber d A)
    (hs : s ≠ 0) {x : M} (hx : s.val x = 0)
    (hA : L.intersectionNumber d A = 0) (hL : L.intersectionNumber d L = 0)
    (hK : L.intersectionNumber d (canonicalLine E M) = 0) :
    ∃ m n : ℕ, let J := (L.power n).homLine (A.power m)
      0 < finrank ℂ (J.cohomology 2) ∧
        finrank ℂ (J.homLine (canonicalLine E M)).sections = 0 := by
  obtain ⟨m,hm,hm'⟩ := large_twist hp (A.intersectionNumber d (canonicalLine E M))
    (1 - finrank ℂ (holomorphicCohomology E M 1) + finrank ℂ (holomorphicCohomology E M 2))
  obtain ⟨n,hn⟩ := (eventually_finrank_homLine_pow_zero hs hx (A.power m)).exists
  have hA' := (intersectionNumber_comm d A L).trans hA
  have hK' := (intersectionNumber_comm d (canonicalLine E M) L).trans hK
  refine ⟨m,n,?_,g.finrank_zero_of_neg ?_⟩
  · have hr := surfaceRiemannRoch_three_terms_of_algebraicDimension_two d ha
      ((L.power n).homLine (A.power m))
    simp only [intersectionNumber_homLine_left, intersectionNumber_homLine_right,
      intersectionNumber_power_left, intersectionNumber_power_right, hL, hA, hA', hK',
      intersectionNumber_comm d (canonicalLine E M) A, mul_zero, sub_zero, hn] at hr
    rw [mul_sub] at hm'
    omega
  · rw [intersectionNumber_homLine_right, intersectionNumber_homLine_right,
      intersectionNumber_power_right, intersectionNumber_power_right, hA', mul_zero, sub_zero]
    exact sub_neg.mpr hm

end ComplexGeometry.LineCocycle
