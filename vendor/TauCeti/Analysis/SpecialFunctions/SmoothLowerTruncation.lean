/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/SpecialFunctions/SmoothLowerTruncation.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# The smooth lower truncation

For `a < b` the smooth lower truncation `TauCeti.smoothLowerTruncation a b` is at least `a`
everywhere and equal to `s` for `s ≥ b`; it keeps denominators such as `‖∇ψ‖²` away from zero
without changing them where they are already large. It is built from Mathlib's smooth transition
`Real.smoothTransition`, and a smooth transition `a + (b - a) τ(x)` from `a` to `b` lies between
them.

## Main declarations

* `TauCeti.add_sub_mul_smoothTransition_mem_uIcc`: `a + (b - a) τ(x)` lies between `a` and `b`.
* `TauCeti.smoothLowerTruncation`: a smooth substitute for the truncation `s ↦ max s a`, equal to
  `a` on `(-∞, a]`, to `s` on `[b, ∞)`, and below `b` on `(-∞, b)`.
* `TauCeti.smoothLowerTruncation_mem_uIcc`,
  `TauCeti.smoothLowerTruncation_mem_uIcc_of_div_le_one`: it lies between `a` and `s`, and up to
  the threshold between `a` and `b`.
* `TauCeti.smoothLowerTruncation_lt_iff`, `TauCeti.smoothLowerTruncation_eq_iff`: above `b` its
  sublevel sets and levels are those of the identity.
-/

public section

noncomputable section

open Set

namespace TauCeti

/-- The **smooth lower truncation** `a + τ((s - a) / (b - a)) (s - a)` between the levels `a` and
`b`, for the smooth transition `τ` from `0` to `1`: a smooth substitute for the truncation
`s ↦ max s a`. For `a < b` it is the constant `a` on `(-∞, a]`
(`TauCeti.smoothLowerTruncation_of_le_left`), the identity on `[b, ∞)`
(`TauCeti.smoothLowerTruncation_of_right_le`) and below `b` on `(-∞, b)`
(`TauCeti.smoothLowerTruncation_lt_of_lt`). It is at least `a` everywhere
(`TauCeti.le_smoothLowerTruncation`) and at most `s` on `[a, ∞)`
(`TauCeti.smoothLowerTruncation_le_self`). -/
def smoothLowerTruncation (a b s : ℝ) : ℝ :=
  a + Real.smoothTransition ((s - a) / (b - a)) * (s - a)

/-- Unfolding lemma for `TauCeti.smoothLowerTruncation`. -/
theorem smoothLowerTruncation_def (a b s : ℝ) :
    smoothLowerTruncation a b s = a + Real.smoothTransition ((s - a) / (b - a)) * (s - a) :=
  (rfl)

/-- The smooth lower truncation is smooth. -/
theorem contDiff_smoothLowerTruncation (a b : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (smoothLowerTruncation a b) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_id.sub contDiff_const))

/-- The smooth lower truncation is the constant `a` where `(s - a) / (b - a) ≤ 0`, that is on the
side of `a` away from `b`. -/
theorem smoothLowerTruncation_of_div_nonpos {a b s : ℝ} (h : (s - a) / (b - a) ≤ 0) :
    smoothLowerTruncation a b s = a := by
  rw [smoothLowerTruncation_def, Real.smoothTransition.zero_of_nonpos h, zero_mul, add_zero]

/-- The smooth lower truncation is the identity where `1 ≤ (s - a) / (b - a)`, that is beyond `b`
on the side away from `a`. -/
theorem smoothLowerTruncation_of_one_le_div {a b s : ℝ} (h : 1 ≤ (s - a) / (b - a)) :
    smoothLowerTruncation a b s = s := by
  rw [smoothLowerTruncation_def, Real.smoothTransition.one_of_one_le h, one_mul, add_sub_cancel]

/-- The smooth lower truncation is the constant `a` on `(-∞, a]`. -/
theorem smoothLowerTruncation_of_le_left {a b s : ℝ} (hab : a ≤ b) (hs : s ≤ a) :
    smoothLowerTruncation a b s = a :=
  smoothLowerTruncation_of_div_nonpos (div_nonpos_iff.2 (Or.inr ⟨by linarith, by linarith⟩))

/-- The smooth lower truncation is the identity on `[b, ∞)`. -/
theorem smoothLowerTruncation_of_right_le {a b s : ℝ} (hab : a < b) (hs : b ≤ s) :
    smoothLowerTruncation a b s = s :=
  smoothLowerTruncation_of_one_le_div ((one_le_div (sub_pos.2 hab)).2 (by linarith))

/-- The smooth lower truncation is at least `a`. -/
theorem le_smoothLowerTruncation {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    a ≤ smoothLowerTruncation a b s := by
  rcases le_or_gt s a with hsa | hsa
  · rw [smoothLowerTruncation_of_le_left hab hsa]
  · rw [smoothLowerTruncation_def, le_add_iff_nonneg_right]
    exact mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 hsa.le)

end TauCeti
