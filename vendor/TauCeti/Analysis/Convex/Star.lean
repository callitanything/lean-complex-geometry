/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Convex/Star.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Tactic.Linarith

/-!
# Star-convex sets: dilates, germs and complements of closed half-subspaces

The dilates of a set `s` star-convex about `0` increase with the factor: `p • s ⊆ q • s` for
`0 ≤ p ≤ q` (`StarConvex.smul_mono`), and in particular for a convex set containing `0`
(`Convex.smul_mono_of_zero_mem`). Thresholds defined by dilates, such as successive minima, are
monotone because of this. A step `ε • w` that stays in a set star-convex at `p` may be shrunk to
any smaller nonnegative step (`StarConvex.add_smul_mem_of_le`). A function continuous on a set
star-convex about `a` is continuous along each segment `t ↦ a + t • (p - a)`, `t ∈ [0, 1]`
(`StarConvex.continuousOn_comp_add_smul_sub`), and every segment from a point of the set towards
the centre stays in the set (`StarConvex.add_smul_center_sub_mem`).

For a subspace `W` of a vector space `E` over a linearly ordered field and a linear functional
`φ` on `E`, the set `{x ∈ W | φ x ≤ 0}` is a closed half of `W`. Its complement in `E` is
star-convex about any `v ∈ W` with `0 < φ v`
(`TauCeti.starConvex_compl_setOf_mem_and_nonpos`): a segment from `v` that ends outside `W`
leaves `W` at once, and one that ends in `W` stays where `φ` is positive. This is the
subspace analogue of Mathlib's `starConvex_compl_Iic`. Every neighbourhood of `0` in a real
topological vector space contains such a centre outside the closed half-subspace, a small
positive multiple of any `v ∈ W` with `0 < φ v`
(`TauCeti.exists_mem_starConvex_compl_setOf_mem_and_nonpos`).

Steps from the centre `c` of a star-convex set `S` only depend on `S` near `c`: if `S` contains
`c + ε • w` for some `ε > 0` and agrees with `S'` near `c`, then `S'` contains `c + t • w` for all
small `t > 0` (`StarConvex.eventually_add_smul_mem_of_eventuallyEq`), and likewise for two-sided
steps `c ± t • w` (`StarConvex.exists_add_sub_smul_mem_of_eventuallyEq`). In particular, two sets
`C` and `C'` closed under multiplication by nonnegative scalars whose translates `c +ᵥ C` and
`c +ᵥ C'` agree near `c` are equal (`TauCeti.eq_of_vadd_eventuallyEq`).

If a nonempty set `t` is star-convex about every point of `s`, then `s ⊆ t`
(`Set.Nonempty.subset_of_forall_starConvex`). The points about which a set is star-convex form a
convex set (`Set.convex_setOf_starConvex`).

## References

`Convex.smul_mono_of_zero_mem` follows the lemma of the same name in the successive-minima
proposal for Mathlib by Kevin H. Wilson, `Mathlib/Analysis/Convex/Basic.lean` at
<https://github.com/khwilson/mathlib4/blob/8423d1c878e50d8504a230ffd9b6ec76ce6a08eb/Mathlib/Analysis/Convex/Basic.lean>
(Apache 2.0).
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E]

/-- The complement of the closed half-subspace `{x ∈ W | φ x ≤ 0}` is star-convex about any
`v ∈ W` with `0 < φ v`. -/
theorem starConvex_compl_setOf_mem_and_nonpos {W : Submodule 𝕜 E} {φ : E →ₗ[𝕜] 𝕜} {v : E}
    (hv : v ∈ W) (hφv : 0 < φ v) : StarConvex 𝕜 v {x | x ∈ W ∧ φ x ≤ 0}ᶜ := by
  rintro x hx a b ha hb hab ⟨hmem, hle⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hle
  rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero] at hab
    subst hab
    linarith
  · have hxW : x ∈ W := by
      have h : b • x ∈ W := by simpa using W.sub_mem hmem (W.smul_mem a hv)
      exact (W.smul_mem_iff hb.ne').1 h
    exact hx ⟨hxW, by nlinarith⟩

end TauCeti

section Dilate

open scoped Pointwise

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {s : Set E} {p q : 𝕜}

end Dilate

/-! ### Germs of star-convex sets and of cones -/

section Germ

open Filter Topology
open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V] {S S' : Set V} {c w : V} {ε : ℝ}

namespace TauCeti

end TauCeti

end Germ
