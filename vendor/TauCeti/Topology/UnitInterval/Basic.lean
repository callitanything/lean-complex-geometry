/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/UnitInterval/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Basic constructions on the unit interval

Elementary maps and lemmas for the unit interval `I = Set.Icc (0 : ℝ) 1` and, more generally, for
the unit intervals `Set.Icc (0 : R) 1`, `Set.Ioc (0 : R) 1` and `Set.Ioo (0 : R) 1` of an ordered
ring `R`, whose algebraic structure Mathlib provides in
`Mathlib.Algebra.Order.Interval.Set.Instances`:

* The tent map `TauCeti.iccTent : Icc 0 1 → Icc 0 1`, `t ↦ min (2 t) (2 - 2 t)`, which is `2 t`
  where `2 t ≤ 1` and `2 - 2 t` where `1 ≤ 2 t`, together with its value formula, continuity, and
  vanishing at both endpoints. For `R = ℝ` it rises linearly from `0` to `1` on `[0, 1 / 2]` and
  falls back to `0` on `[1 / 2, 1]`; for `R = ℤ`, where `Icc 0 1 = {0, 1}`, it is constantly `0`.
* The endpoint `1` of `(0, 1]` maps to the endpoint `1` of `[0, 1]`.
* The inclusions `(0, 1] → [0, 1]` and `(0, 1) → (0, 1]` are open embeddings omitting exactly
  the endpoints `0` and `1` respectively, and a continuous map on `[0, 1]` is determined by its
  endpoint values and its values on `(0, 1)`.
* The orientation-reversing involution `t ↦ 1 - t` on `(0, 1)`, counterpart to
  `unitInterval.symmHomeomorph`, and its compatibility with `unitInterval.symm` for `R = ℝ`.

## Main declarations

* `Set.Icc.convexComb_injective`: convex interpolation between distinct points of a real
  closed interval is injective in its unit-interval parameter.
* `unitInterval.coe_mul_mem_Icc`: for `t` in the unit interval and `0 ≤ d`, `t d ∈ [0, d]`.
* `Set.Icc.dist_convexComb_left`: the convex combination of `x` and `y` with parameter `s` lies
  at distance `s * dist x y` from `x`.

* `TauCeti.iccTent`: the tent map `t ↦ min (2 t) (2 - 2 t)` on `Set.Icc (0 : R) 1`.
* `TauCeti.coe_iccTent`, `TauCeti.continuous_iccTent`, `TauCeti.iccTent_zero`,
  `TauCeti.iccTent_one`: the coercion formula, continuity, and vanishing at `0` and `1` of
  `TauCeti.iccTent`.
* `TauCeti.inclusion_Ioc_Icc_one`: the endpoint `1` of `(0, 1]` maps to `1 : Set.Icc (0 : R) 1`.
* `TauCeti.isOpenEmbedding_inclusion_Ioc_Icc_unitInterval`,
  `TauCeti.notMem_range_inclusion_Ioc_Icc_unitInterval_iff`: the open embedding `(0, 1] → [0, 1]`
  omits exactly `0`.
* `TauCeti.isOpenEmbedding_inclusion_Ioo_Ioc_zero_one`,
  `TauCeti.notMem_range_inclusion_Ioo_Ioc_zero_one_iff`: the open embedding `(0, 1) → (0, 1]`
  omits exactly `1`.
* `TauCeti.unitInterval_continuousMap_ext_of_eqOn_Ioo`: maps in `C(unitInterval, X)` agreeing at
  `0`, at `1` and on `(0, 1)` are equal.
* `TauCeti.iooSymmHomeomorph`, `TauCeti.coe_iooSymmHomeomorph`,
  `TauCeti.iooSymmHomeomorph_iooSymmHomeomorph`, `TauCeti.iooSymmHomeomorph_symm`: the
  orientation-reversing involutive homeomorphism `t ↦ 1 - t` on `Set.Ioo (0 : R) 1`, for a
  preordered additive group with one `R` in which subtraction is continuous.
* `TauCeti.inclusion_Ioo_Icc_iooSymmHomeomorph`: for `R = ℝ`, `TauCeti.iooSymmHomeomorph` agrees
  with `unitInterval.symm` under the inclusion `(0, 1) ↪ [0, 1]`.
-/

public section

open Set Topology
open scoped unitInterval

namespace TauCeti

section Tent

variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- The tent map `t ↦ min (2 t) (2 - 2 t)` on the unit interval `Set.Icc (0 : R) 1`: it is `2 t`
where `2 t ≤ 1` and `2 - 2 t` where `1 ≤ 2 t`. For `R = ℝ` it rises linearly from `0` to `1` on
`[0, 1 / 2]` and falls back to `0` on `[1 / 2, 1]`. -/
def iccTent (t : Icc (0 : R) 1) : Icc (0 : R) 1 :=
  ⟨min (2 * t) (2 - 2 * t),
    le_min (mul_nonneg zero_le_two t.property.1)
      (sub_nonneg.2 (mul_le_of_le_one_right zero_le_two t.property.2)),
    min_le_iff.2 <| (le_total (2 * t : R) 1).imp id fun h ↦
      sub_le_iff_le_add'.2 <| one_add_one_eq_two.symm.trans_le <| add_le_add_left h 1⟩

/-- The value of `TauCeti.iccTent t` is `min (2 t) (2 - 2 t)`. -/
@[simp]
theorem coe_iccTent (t : Icc (0 : R) 1) : (iccTent t : R) = min (2 * (t : R)) (2 - 2 * t) := (rfl)

/-- The tent map on the unit interval is continuous when subtraction and `min` are continuous
on `R`. -/
@[fun_prop]
theorem continuous_iccTent [TopologicalSpace R] [ContinuousSub R] [ContinuousInf R] :
    Continuous (iccTent (R := R)) := by
  -- `2 * x = x - (0 - x)`, so doubling is continuous without assuming `ContinuousMul R`.
  have h2 : Continuous fun x : R ↦ 2 * x :=
    (continuous_id.sub (continuous_const (y := (0 : R)) |>.sub continuous_id)).congr fun x ↦ by
      simp [two_mul]
  have hv : Continuous fun t : Icc (0 : R) 1 ↦ 2 * (t : R) := h2.comp continuous_subtypeVal
  unfold iccTent
  exact (hv.inf (continuous_const.sub hv)).subtype_mk _

/-- The tent map vanishes at `0`. -/
@[simp]
theorem iccTent_zero : iccTent (0 : Icc (0 : R) 1) = 0 := by
  ext
  simp

/-- The tent map vanishes at `1`. -/
@[simp]
theorem iccTent_one : iccTent (1 : Icc (0 : R) 1) = 0 := by
  ext
  norm_num

end Tent

section IooSymm

variable {R : Type*} [AddCommGroupWithOne R] [Preorder R] [IsOrderedAddMonoid R]
  [TopologicalSpace R] [ContinuousSub R]

end IooSymm

end TauCeti
