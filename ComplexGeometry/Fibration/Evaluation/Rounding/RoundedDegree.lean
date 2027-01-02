module

public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree
public import ComplexGeometry.Curve.Divisor.DivisorDegree

/-!
# Sharp degree bound for a rounded rational divisor
-/

public section

open Function Set
open scoped Classical

namespace ComplexGeometry.CurveDivisor

variable {B : Type*} [TopologicalSpace B] [CompactSpace B]
  (Q : Function.locallyFinsupp B ℚ) (d : ℤ) (k : ℕ)

theorem roundedDegree_of_eq_floor (D : Function.locallyFinsupp B ℤ)
    (hD : ∀ b, D b = ⌊(k : ℚ) * Q b⌋) :
    roundedDegree Q d k = (k : ℤ) * d + degree D := by
  have hsub : Function.support D ⊆ (Q.finite_support.toFinset : Set B) := by
    intro b hb
    by_contra hnot
    have hq : Q b = 0 := by simpa using hnot
    apply hb
    rw [hD b, hq]
    simp
  change (k : ℤ) * d + ∑ b ∈ Q.finite_support.toFinset, ⌊(k : ℚ) * Q b⌋ =
    (k : ℤ) * d + ∑ᶠ b, D b
  rw [finsum_eq_sum_of_support_subset _ hsub]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  exact (hD b).symm

theorem roundedDegree_le :
    (roundedDegree Q d k : ℚ) ≤ (k : ℚ) * rationalDegree Q d := by
  simp only [roundedDegree, rationalDegree, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_sum, mul_add, Finset.mul_sum]
  apply (add_le_add_iff_left _).mpr
  apply Finset.sum_le_sum
  intro b hb
  exact Int.floor_le _

theorem roundedDegree_eq_iff :
    (roundedDegree Q d k : ℚ) = (k : ℚ) * rationalDegree Q d ↔
      commonDenominator Q ∣ k := by
  simp only [roundedDegree, rationalDegree, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_sum, mul_add, Finset.mul_sum]
  rw [add_left_cancel_iff]
  rw [Finset.sum_eq_sum_iff_of_le (fun b hb ↦ Int.floor_le _)]
  rw [commonDenominator_dvd_iff]
  constructor
  · intro h b
    by_cases hb : b ∈ Q.finite_support.toFinset
    · exact (floor_mul_eq_iff_den_dvd k (Q b)).mp (h b hb)
    · have hz : Q b = 0 := by simpa using hb
      simp [hz]
  · intro h b hb
    exact (floor_mul_eq_iff_den_dvd k (Q b)).mpr (h b)

theorem roundedDegree_commonDenominator :
    (roundedDegree Q d (commonDenominator Q) : ℚ) =
      (commonDenominator Q : ℚ) * rationalDegree Q d := by
  exact (roundedDegree_eq_iff Q d _).mpr dvd_rfl

end ComplexGeometry.CurveDivisor
