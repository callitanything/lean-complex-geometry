/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, GPT-6
-/
-- Modified copy of TauCeti/Topology/ContinuousMap/CompactlySupported.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Analysis.RCLike.ContinuousMap
public import Mathlib.Topology.Order.Compact

/-!
# Maps on compactly supported continuous functions

Order and `nnrealPart` lemmas for Mathlib's `CompactlySupportedContinuousMap.toReal`, the map
`C_c(X, ℝ≥0) → C_c(X, ℝ)`: it sends `0` to `0`, it is an order embedding, and on nonnegative
functions it is inverse to `CompactlySupportedContinuousMap.nnrealPart`.

`CompactlySupportedContinuousMap.realToRCLike` views a compactly supported real function as a
compactly supported `𝕜`-valued function, the `C_c` form of `ContinuousMap.realToRCLike`.

The forgetful map from compactly supported to continuous functions preserves
addition and constant scalar multiplication whenever those operations are defined.

On a linearly ordered domain, a compactly supported continuous function is dominated by a
constant multiple of the indicator of a closed interval.

A real linear functional on `C_c(X, F)` bounded above by `C` on functions of norm at most one
supported in a set `K` satisfies `|L f| ≤ C * c` for every nonnegative `c` and every function `f`
supported in `K` with pointwise norm at most `c`
(`CompactlySupportedContinuousMap.abs_le_mul_of_forall_le`).

A compactly supported continuous function on `X` extends by zero along an open embedding
`e : X → Y` into an `R₁` space to a compactly supported continuous function on `Y`
(`CompactlySupportedContinuousMap.extendZero`). Every compactly supported continuous function on
`Y` whose support lies in the range of `e` arises this way
(`CompactlySupportedContinuousMap.exists_extendZero_eq`), and conversely the support of an
extension by zero is the image of the original support. The extension by zero is injective and
preserves zero, addition and scalar multiplication.
-/

public section

open Set
open scoped ENNReal NNReal CompactlySupported

namespace CompactlySupportedContinuousMap

variable {X : Type*} [TopologicalSpace X]

section RCLike

variable (𝕜 : Type*) [RCLike 𝕜]

end RCLike

section Order

variable [LinearOrder X] [ClosedIicTopology X] [ClosedIciTopology X] [Nonempty X]
  {E : Type*} [SeminormedAddGroup E]

end Order

section ExtendZero

open Topology

variable {Y β : Type*} [TopologicalSpace Y] [R1Space Y] [TopologicalSpace β] {e : X → Y}

section Zero

variable [Zero β]

/-- The extension by zero of a compactly supported continuous function along an open embedding
`e` into an `R₁` space: it agrees with `f` on the range of `e` and vanishes off it. -/
noncomputable def extendZero (he : IsOpenEmbedding e) (f : C_c(X, β)) : C_c(Y, β) where
  toFun := Function.extend e f 0
  continuous_toFun := continuous_of_tsupport fun y hy ↦ by
    have hsub : tsupport (Function.extend e f 0) ⊆ range e :=
      (closure_mono (Function.support_extend_zero_subset.trans (image_mono subset_closure))).trans
        ((f.hasCompactSupport.image he.continuous).closure_subset_of_isOpen he.isOpen_range
          (image_subset_range _ _))
    obtain ⟨x, rfl⟩ := hsub hy
    rw [← he.continuousAt_iff, Function.extend_comp he.injective]
    exact f.continuous.continuousAt
  hasCompactSupport' := (f.hasCompactSupport.image he.continuous).closure_of_subset
    (Function.support_extend_zero_subset.trans (image_mono subset_closure))

/-- The extension by zero agrees with `f` along the embedding. -/
@[simp]
theorem extendZero_apply (he : IsOpenEmbedding e) (f : C_c(X, β)) (x : X) :
    f.extendZero he (e x) = f x :=
  he.injective.extend_apply _ _ x

/-- The extension by zero vanishes off the range of the embedding. -/
@[simp]
theorem extendZero_apply_of_notMem_range (he : IsOpenEmbedding e) (f : C_c(X, β)) {y : Y}
    (hy : y ∉ range e) : f.extendZero he y = 0 :=
  Function.extend_apply' _ _ _ hy

/-- The topological support of the extension by zero is the image of the topological support. -/
theorem tsupport_extendZero (he : IsOpenEmbedding e) (f : C_c(X, β)) :
    tsupport (f.extendZero he) = e '' tsupport f := by
  refine subset_antisymm ?_ <| (image_closure_subset_closure_image he.continuous).trans
    (closure_mono (Function.support_extend_zero he.injective).superset)
  intro y hy
  have hycl : y ∈ closure (e '' tsupport f) :=
    closure_mono (Function.support_extend_zero_subset.trans (image_mono subset_closure)) hy
  obtain ⟨x, rfl⟩ := (f.hasCompactSupport.image he.continuous).closure_subset_of_isOpen
    he.isOpen_range (image_subset_range _ _) hycl
  refine ⟨x, ?_, rfl⟩
  rwa [← (isClosed_tsupport f).closure_eq, he.isInducing.closure_eq_preimage_closure_image]

end Zero

end ExtendZero

end CompactlySupportedContinuousMap
