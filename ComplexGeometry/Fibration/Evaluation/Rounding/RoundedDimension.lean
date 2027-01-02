module

import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDegree
public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree

/-!
# The genus-zero dimension formula in the three degree ranges
-/

public section

open Function Set
open scoped Classical

namespace ComplexGeometry.CurveDivisor

variable {B : Type*} [TopologicalSpace B] [CompactSpace B]
  (Q : Function.locallyFinsupp B ℚ) (d : ℤ) (k : ℕ)

theorem roundedDimension_of_neg (hd : rationalDegree Q d < 0) (hk : 0 < k) :
    (roundedDegree Q d k + 1).toNat = 0 := by
  have hh := roundedDegree_le Q d k
  have hkq : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have hn : (roundedDegree Q d k : ℚ) < 0 := hh.trans_lt (mul_neg_of_pos_of_neg hkq hd)
  have hn' : roundedDegree Q d k < 0 := by exact_mod_cast hn
  apply Int.toNat_of_nonpos
  omega

theorem roundedDimension_of_zero (hd : rationalDegree Q d = 0) :
    (roundedDegree Q d k + 1).toNat =
      if commonDenominator Q ∣ k then 1 else 0 := by
  have hh : roundedDegree Q d k ≤ 0 := by
    have hh := roundedDegree_le Q d k
    rw [hd, mul_zero] at hh
    exact_mod_cast hh
  by_cases hdiv : commonDenominator Q ∣ k
  · have he := (roundedDegree_eq_iff Q d k).mpr hdiv
    rw [hd, mul_zero] at he
    have he' : roundedDegree Q d k = 0 := by exact_mod_cast he
    simp [hdiv, he']
  · have hn : roundedDegree Q d k ≠ 0 := by
      intro he
      apply hdiv
      apply (roundedDegree_eq_iff Q d k).mp
      simp [he, hd]
    have hz : roundedDegree Q d k + 1 ≤ 0 := by omega
    simp [hdiv, Int.toNat_of_nonpos hz]

theorem one_lt_roundedDimension_of_pos (hd : 0 < rationalDegree Q d) :
    1 < (roundedDegree Q d (commonDenominator Q) + 1).toNat := by
  have he := roundedDegree_commonDenominator Q d
  have hk : (0 : ℚ) < commonDenominator Q := Nat.cast_pos.mpr (commonDenominator_pos Q)
  have hn : (0 : ℚ) < roundedDegree Q d (commonDenominator Q) := by
    rw [he]
    exact mul_pos hk hd
  have hn' : 0 < roundedDegree Q d (commonDenominator Q) := by exact_mod_cast hn
  omega

theorem roundedDimension_le :
    (roundedDegree Q d k + 1).toNat ≤ (⌈rationalDegree Q d⌉₊ + 1) * (k + 1) := by
  have hceil : rationalDegree Q d ≤ (⌈rationalDegree Q d⌉₊ : ℚ) := Nat.le_ceil _
  have hh := (roundedDegree_le Q d k).trans
    (mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg k))
  have hi : roundedDegree Q d k ≤ (k : ℤ) * (⌈rationalDegree Q d⌉₊ : ℤ) := by
    exact_mod_cast hh
  have hnonneg : (0 : ℤ) ≤ (k : ℤ) * (⌈rationalDegree Q d⌉₊ : ℤ) := by positivity
  have ht : (roundedDegree Q d k + 1).toNat ≤ k * ⌈rationalDegree Q d⌉₊ + 1 := by
    apply Int.toNat_le.mpr
    push_cast
    omega
  nlinarith

end ComplexGeometry.CurveDivisor
