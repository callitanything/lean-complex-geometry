/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
-- Modified copy of TauCeti/Topology/UnitInterval.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.ProjIcc

/-!
# Partitions and clipped subdivisions of intervals

`unitInterval.Partition n` is a monotone sequence `0 = t₀ ≤ ⋯ ≤ tₙ = 1` in the unit interval.
It indexes the segments of the tube neighbourhoods of paths in
`TauCeti.Topology.Homotopy.TubeNeighborhood`.

Mathlib's `Set.Icc.addNSMul` gives equally spaced subdivisions clipped at the right endpoint.
We give its closed form and continuity in the step size. Step sizes tending to a positive limit
along a filter reach the endpoint after a single number of steps, eventually along the filter;
for positive step sizes continuous at a parameter, this number is valid throughout a
neighbourhood, which permits locally finite compositions without a global positive lower bound.

Finally, `unitInterval.abs_coe_le_one` and `Set.abs_projIcc_le` bound the absolute value of a
point of the unit interval by `1`, and that of the projection onto a symmetric interval
`[-a, a]` by `a`. These are the side conditions for scaling by a factor `b` with `|b| ≤ 1`.
Similarly `unitInterval.abs_two_mul_sub_one_le_one` bounds `|2t - 1|` by `1`, for the
reparametrisation `t ↦ 2t - 1` of the unit interval onto `[-1, 1]`.

The subdivision of the unit interval into `r` equal arcs `[i/r, (i+1)/r]` is described by
`unitInterval.arcPoint r i a`, the point `(i + a) / r` at parameter `a` of the `i`-th arc, and
conversely by `unitInterval.arcIndex r s` and `unitInterval.arcParam r s`, the arc containing a
point `s` and the position of `s` in it, the end point `1` being counted in the last arc.

`unitInterval.dyadicArcParam i` continuously rescales the dyadic arc
`[1 / 2^(i+1), 1 / 2^i]` to the unit interval using `Set.projIcc`. It stays at the corresponding
endpoint outside the arc, so the arc of index `i + 1` finishes before that of index `i` starts.
`unitInterval.isOpenEmbedding_coe_Ioo` states that the inclusion `[0, 1] → ℝ` is an open embedding
on `(0, 1)`, which charts the interior of the unit interval in `ℝ`.
-/

-- Ported from https://github.com/leanprover-community/mathlib4/pull/44183.

public section

namespace unitInterval

namespace Partition

end Partition

end unitInterval

open Filter Set Topology

namespace Set

end Set

namespace Set.Icc

/-- With a nonnegative step, the lower clipping in `addNSMul` is redundant. -/
@[simp]
theorem coe_addNSMul {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] {a b δ : α} (h : a ≤ b) (hδ : 0 ≤ δ) (n : ℕ) :
    (addNSMul h δ n : α) = min b (a + n • δ) := by
  rw [addNSMul, coe_projIcc, max_eq_right]
  exact le_min h (le_add_of_nonneg_right (nsmul_nonneg hδ n))

/-- Each point of the clipped subdivision varies continuously with its step size. -/
@[fun_prop]
theorem continuous_addNSMul {α : Type*} [AddCommGroup α] [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [ContinuousAdd α]
    {a b : α} (h : a ≤ b) (n : ℕ) :
    Continuous fun δ : α ↦ addNSMul h δ n := by
  unfold addNSMul
  fun_prop

/-- Step sizes tending to a positive limit along a filter reach the right endpoint after a single
number of steps, eventually along that filter. In particular, positive step sizes continuous at a
parameter do so on a neighbourhood of that parameter. -/
theorem exists_eventually_addNSMul_eq_right {α X : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] [Archimedean α] [TopologicalSpace α] [OrderTopology α]
    {a b : α} (h : a ≤ b) {δ : X → α} {l : Filter X} {c : α}
    (hδ : Tendsto δ l (𝓝 c)) (hc : 0 < c) :
    ∃ N : ℕ, ∀ᶠ y in l, ∀ n ≥ N, addNSMul h (δ y) n = b := by
  obtain ⟨d, e, hcde, hde, hpos⟩ := exists_Icc_mem_subset_of_mem_nhds (Ioi_mem_nhds hc)
  have hd0 : 0 < d := hpos (left_mem_Icc.2 (hcde.1.trans hcde.2))
  obtain ⟨N, hN⟩ := Archimedean.arch (b - a) hd0
  refine ⟨N, ?_⟩
  filter_upwards [hδ hde] with y hy n hn
  rw [coe_addNSMul h (hd0.le.trans hy.1), min_eq_left]
  exact sub_le_iff_le_add'.mp
    (hN.trans ((nsmul_le_nsmul_left hd0.le hn).trans (nsmul_le_nsmul_right hy.1 n)))

end Set.Icc

/-! ### Equal subdivisions of the unit interval -/

namespace unitInterval

end unitInterval
