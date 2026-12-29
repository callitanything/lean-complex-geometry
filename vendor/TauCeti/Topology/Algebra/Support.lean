/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Support.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.ContinuousMap.CocompactMap
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Order.Compact

/-!
# Topological support of a translate

The topological support of a right translate of a function on a topological group, and of a
function transported along a homeomorphism, next to Mathlib's `mulTSupport_comp_eq_preimage`.

## Main results

* `TauCeti.mulTSupport_comp_mul_right`: the topological multiplicative support of
  `fun y => f (y * x)` is the preimage of that of `f` under `(· * x)`, with additive version
  `TauCeti.tsupport_comp_add_right`.
* `TauCeti.mulTSupport_comp_div_right`: the topological multiplicative support of
  `fun y => f (y / x)` is the preimage of that of `f` under `(· / x)`, with additive version
  `TauCeti.tsupport_comp_sub_right`.
* `Homeomorph.tsupport_comp_symm`: transporting a function `F` along a homeomorphism `e` gives
  `F ∘ e⁻¹`, whose topological support is `e(tsupport F)`, with multiplicative version
  `Homeomorph.mulTSupport_comp_symm`.
* `Homeomorph.tsupport_comp_symm_subset_interior_image`: support in the interior of a set is
  transported to support in the interior of its image, with multiplicative version
  `Homeomorph.mulTSupport_comp_symm_subset_interior_image`.
* `TauCeti.preimage_one_subset_tsupport`: the set where a function equals one lies in its
  topological support.
* `TauCeti.eq_zero_of_notMem_tsupport_norm`: a section of a family of normed groups vanishes off
  the topological support of its fibre norm, and `TauCeti.tsupport_norm_smul_subset_left`: the
  topological support of the fibre norm of `c • X` lies in that of `c`.
* `Continuous.smul_of_continuousOn_of_tsupport_subset`: a continuous function supported
  in `U`, times a function continuous on `U`, is continuous.
* `Continuous.continuousOn_smul_comp_snd_of_continuousAt`: for `f` continuous,
  `(x, y) ↦ F (x, y) • f y` is continuous on `s ×ˢ univ` when `F` is continuous at every `(x, y)`
  with `x ∈ s` and `y ∈ tsupport f`.
* `TauCeti.tsupport_snd_smul_fst_subset`: the topological support of `(x, y) ↦ f y • g x` lies in
  `tsupport g ×ˢ tsupport f`.
* `IsClosed.tsupport_subset_iff`: a function has topological support in a closed set `s` exactly
  when it vanishes off `s`, with multiplicative version `IsClosed.mulTSupport_subset_iff`.
* `TauCeti.disjoint_tsupport_iff_eventuallyEq`: a set is disjoint from the topological support of
  `f` exactly when `f` vanishes near it, with multiplicative version
  `TauCeti.disjoint_mulTSupport_iff_eventuallyEq`.
* `TauCeti.eventuallyEq_zero_of_tsupport_subset_Ioi`: a function whose topological support lies
  in `Set.Ioi a` vanishes near every point `r ≤ a`.
* `HasCompactSupport.comp_of_forall_mem_imp_mem`: a function of `Ψ y` that vanishes outside `T` is
  compactly supported when the preimage of `T` under `Ψ` lies in a compact set.
* `HasCompactSupport.comp_subtypeVal`: the restriction of a compactly supported function to a set
  containing its topological support is compactly supported.
* `HasCompactSupport.comp_cocompactMap`: the pullback of a compactly supported function along a
  cocompact map is compactly supported, with multiplicative version
  `HasCompactMulSupport.comp_cocompactMap`.
* `HasCompactSupport.comp_prodMk_right` and `HasCompactSupport.comp_prodMk_left`: the slices
  `y ↦ f (x, y)` and `x ↦ f (x, y)` of a compactly supported function on a product are compactly
  supported, with multiplicative versions `HasCompactMulSupport.comp_prodMk_right` and
  `HasCompactMulSupport.comp_prodMk_left`.
* `HasCompactSupport.of_tsupport_subset_ball`: in a proper space, a function whose topological
  support lies in a ball is compactly supported, with multiplicative version
  `HasCompactMulSupport.of_mulTSupport_subset_ball`.
* `HasCompactSupport.of_tsupport_subset_image`: a function whose topological support lies in the
  image of a compact set under a map continuous on it is compactly supported, with multiplicative
  version `HasCompactMulSupport.of_mulTSupport_subset_image`.
* `HasCompactSupport.mono_of_eq_zero`: a function vanishing wherever a compactly supported
  function vanishes is compactly supported, with multiplicative version
  `HasCompactMulSupport.mono_of_eq_one`.
* `HasCompactSupport.of_forall_mem_support_eq_one`: a function is compactly supported when a
  compactly supported function is equal to `1` on its support.
* `TauCeti.tsupport_subset_tsupport_of_forall_eq_one`: the topological support of `f` lies in that
  of `g` when `g` is equal to `1` on the topological support of `f`; likewise for their images
  under a map (`TauCeti.image_tsupport_subset_of_forall_eq_one`).
* `IsCompact.hasCompactSupport_indicator_sub`: a translate `x ↦ s.indicator f (x - a)` of the
  indicator of a compact set in a topological additive group is compactly supported.
* `TauCeti.hasCompactSupport_pi_iff`: a function with values in a finite product is compactly
  supported exactly when every coordinate is, with multiplicative version
  `TauCeti.hasCompactMulSupport_pi_iff`.
* `HasCompactSupport.fintype_prod`: a product `x ↦ ∏ᵢ gᵢ (xᵢ)` of compactly supported functions
  of the coordinates is compactly supported on the product space.
* `TauCeti.sum_eventuallyEq_of_notMem_tsupport`: near a point outside the topological supports
  of all summands but one, a finite sum agrees with that summand, with multiplicative version
  `TauCeti.prod_eventuallyEq_of_notMem_mulTSupport`.
* `TauCeti.apply_sum_smul_eq_sum_sq_mul_of_notMem_tsupport`: a functional that depends only on
  the germ at `x` and is quadratic under scaling does not mix functions whose topological
  supports at `x` are disjoint.
* `TauCeti.exists_continuous_abs_le_fun_smul_eq`: a continuous scalar function multiplying a
  compactly supported function can be replaced by a globally bounded continuous one.
-/

public section

namespace TauCeti

variable {X G : Type*} [TopologicalSpace X] [Group X] [SeparatelyContinuousMul X] [One G]

section Prod

variable {Y R M : Type*} [Zero R] [Zero M] [SMulWithZero R M]

omit [TopologicalSpace X] [Group X] [SeparatelyContinuousMul X] in
/-- The function `(x, y) ↦ f y • g x` is supported in `support g ×ˢ support f`. -/
theorem support_snd_smul_fst_subset (f : Y → R) (g : X → M) :
    Function.support (fun p : X × Y ↦ f p.2 • g p.1) ⊆ Function.support g ×ˢ Function.support f :=
  fun _ hp ↦ ⟨right_ne_zero_of_smul hp, left_ne_zero_of_smul hp⟩

omit [Group X] [SeparatelyContinuousMul X] in
/-- The function `(x, y) ↦ f y • g x` is supported in `tsupport g ×ˢ tsupport f`. -/
theorem tsupport_snd_smul_fst_subset [TopologicalSpace Y] (f : Y → R) (g : X → M) :
    tsupport (fun p : X × Y ↦ f p.2 • g p.1) ⊆ tsupport g ×ˢ tsupport f :=
  closure_minimal ((support_snd_smul_fst_subset f g).trans
    (Set.prod_mono (subset_tsupport _) (subset_tsupport _)))
    ((isClosed_tsupport _).prod (isClosed_tsupport _))

end Prod

open scoped Topology in
/-- A set `s` is disjoint from the topological multiplicative support of `f` exactly when `f` is
equal to `1` near `s`. -/
@[to_additive /-- A set `s` is disjoint from the topological support of `f` exactly when `f`
vanishes near `s`. -/]
theorem disjoint_mulTSupport_iff_eventuallyEq {Y M : Type*} [TopologicalSpace Y] [One M]
    {f : Y → M} {s : Set Y} : Disjoint s (mulTSupport f) ↔ f =ᶠ[𝓝ˢ s] 1 := by
  simp only [Set.disjoint_left, Filter.EventuallyEq, eventually_nhdsSet_iff_forall,
    notMem_mulTSupport_iff_eventuallyEq]

end TauCeti

namespace Continuous

end Continuous

namespace Homeomorph

variable {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y] [One α]

end Homeomorph

/-- A slice `x ↦ f (x, y)` of a function with compact multiplicative support on a product has
compact multiplicative support. -/
@[to_additive HasCompactSupport.comp_prodMk_left /-- A slice `x ↦ f (x, y)` of a compactly
supported function on a product is compactly supported. -/]
theorem HasCompactMulSupport.comp_prodMk_left {X Y M : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [One M] {f : X × Y → M} (hf : HasCompactMulSupport f)
    (y : Y) : HasCompactMulSupport fun x ↦ f (x, y) :=
  have hK : IsClosed ((·, y) ⁻¹' mulTSupport f) :=
    (isClosed_mulTSupport f).preimage (.prodMk_left y)
  .intro' ((hf.isCompact.image continuous_fst).of_isClosed_subset hK fun x hx ↦ ⟨(x, y), hx, rfl⟩)
    hK fun _ hx ↦ image_eq_one_of_notMem_mulTSupport hx

namespace TauCeti

end TauCeti
