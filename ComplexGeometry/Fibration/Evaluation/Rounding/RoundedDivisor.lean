module

public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree
import Mathlib.Tactic.Positivity.Finset

/-!
# Rounding multiples of a rational divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.CurveDivisor

variable {B : Type*} [TopologicalSpace B] (Q : Function.locallyFinsupp B ℚ)
  (k : ℕ)

/-- Multiply before rounding, also for negative coefficients. -/
def roundedDivisor : Function.locallyFinsupp B ℤ where
  toFun := fun b ↦ ⌊(k : ℚ) * Q b⌋
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' := by
    intro b hb
    obtain ⟨V, hV, hfinite⟩ := Q.supportLocallyFiniteWithinDomain b hb
    refine ⟨V, hV, hfinite.subset ?_⟩
    rintro x ⟨hx, hs⟩
    refine ⟨hx, ?_⟩
    intro hq
    apply hs
    simp [hq]

@[simp] theorem roundedDivisor_apply (b : B) :
    roundedDivisor Q k b = ⌊(k : ℚ) * Q b⌋ := by
  rfl

variable [CompactSpace B]

theorem roundedDivisor_commonDenominator (b : B) :
    ((roundedDivisor Q (commonDenominator Q) b : ℤ) : ℚ) =
      (commonDenominator Q : ℚ) * Q b := by
  rw [roundedDivisor_apply]
  apply (floor_mul_eq_iff_den_dvd _ _).mpr
  exact ((commonDenominator_dvd_iff Q _).mp dvd_rfl) b

theorem roundedDivisor_mul_commonDenominator :
    roundedDivisor Q (commonDenominator Q * k) = k • roundedDivisor Q (commonDenominator Q) := by
  ext b
  change ⌊((commonDenominator Q * k : ℕ) : ℚ) * Q b⌋ =
    (k : ℤ) * roundedDivisor Q (commonDenominator Q) b
  have he : ((commonDenominator Q * k : ℕ) : ℚ) * Q b =
      (((k : ℤ) * roundedDivisor Q (commonDenominator Q) b : ℤ) : ℚ) := by
    push_cast
    rw [roundedDivisor_commonDenominator]
    ring
  rw [he, Int.floor_intCast]

end ComplexGeometry.CurveDivisor
