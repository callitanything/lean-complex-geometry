/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Algebra/SMul.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# Smooth translations and diffeomorphisms from group actions

This file packages the action of an element of a group with a `ContMDiffConstSMul` instance as a
self-diffeomorphism. Unlike `Diffeomorph.smul`, this construction does not require a manifold
structure on the acting group or joint smoothness of the action. Smooth multiplication supplies
the required smoothness of individual left and right translations via self-action instances, as does
smooth addition for additive translations, and a jointly `C^n` right action `(x, g) ↦ op g • x`
likewise induces `ContMDiffConstSMul I' n Gᵐᵒᵖ M`.

It also records that pointwise smoothness of the action of an element of finite order passes to
the finite cyclic group it generates, since every element of that group acts by an iterate.

Finally, an action by `C^n` maps stays one after a continuous linear change of the model vector
space, and after restricting the scalars of a boundaryless model. Both operations keep the
charted space, so the quotient atlas of a free, properly discontinuous action
(`MulAction.instChartedSpaceQuotient`) is literally the same atlas for the new model. The quotient
manifold theorem `MulAction.instIsManifoldQuotient` and the local diffeomorphism
`TauCeti.isLocalDiffeomorph_quotientMk` therefore apply to the new model on the same orbit space.
For a linear change of model, Mathlib's `ContinuousLinearEquiv.toTransContinuousLinearEquiv`
is the identity comparison diffeomorphism there. In particular, the quotient of a complex
manifold by an action by biholomorphisms has as underlying real manifold the quotient of the
underlying real manifold.

## Main declarations

* `ContMDiffMul.contMDiffConstSMul`, `ContMDiffMul.contMDiffConstSMul_op`: smooth multiplication
  gives smooth left and right translations.
* `ContMDiff.contMDiffConstSMul_op`: a jointly `C^n` right action `(x, g) ↦ op g • x` gives
  pointwise `C^n` right translations (`ContMDiffConstSMul`).
* `SetLike.contMDiffConstSMul`: a subobject, such as a submonoid, a subgroup or a submodule, of
  a type acting by `C^n` maps also acts by `C^n` maps.
* `Submodule.contMDiffVAdd`: a submodule of a normed space acts on it by `C^n` translations.
* `ContMDiffSMul.contMDiffConstSMul`: a `C^n` action is by `C^n` maps.
* `ContMDiffSMul.contMDiff_smul_const`: the orbit maps `g ↦ g • x` of a `C^n` action are `C^n`.
* `SetLike.contMDiff_subtypeVal_of_contMDiffSMul`: a subobject, such as a submonoid or a subgroup,
  whose left multiplication on the ambient type is a `C^n` action has a `C^n` inclusion.
* `ContMDiffSMul.mdifferentiableAt_smul_const`: the orbit maps of a `C^n` action, with `n ≠ 0`,
  are differentiable.
* `ContMDiffConstSMul.mdifferentiable_const_smul`, `ContMDiffSMul.mdifferentiable_const_smul`: the
  translations `y ↦ g • y` of an action by `C^n` maps, with `n ≠ 0`, are differentiable.
* `MDifferentiableAt.smul_point_of_apply_smul`: differentiability of a map with
  `f (g • y) = r • f y` at `x` gives its differentiability at the moved point `g • x`.
* `ContMDiffConstSMul.mfderiv_const_smul_comp`, `ContMDiffConstSMul.mfderiv_inv_smul_mfderiv_smul`,
  `ContMDiffConstSMul.mfderiv_smul_mfderiv_inv_smul`,
  `ContMDiffConstSMul.injective_mfderiv_const_smul`: the differentials of these translations
  satisfy the chain rule `d(g •) ∘ d(h •) = d((g * h) •)`, the differentials of the translations
  by `g` and `g⁻¹` are inverse to each other, and each of them is injective.
* `ContMDiffSMul.prod_of_smul_eq`: an action on `M × N` through `C^n` maps to types acting by
  `C^n` actions on `M` and on `N`, such as the factorwise action of a product group, is `C^n`.
* `ContMDiffSMul.contMDiffOn_comp_smul_symm`: in the coordinates `(w, g) ↦ e (g • e.symm w)` of
  a `C^n` partial homeomorphism `e` with `C^n` inverse, a `C^n` action is jointly `C^n`.
* `ContinuousLinearEquiv.contMDiffConstSMul_transContinuousLinearEquiv_iff`: a linear change of
  the model vector space does not change whether an action is by `C^n` maps.
* `ContMDiffConstSMul.restrictScalars`: an action by maps that are `C^n` for a boundaryless model
  over `𝕜'` is by maps that are `C^n` for its scalar restriction to a smaller field `𝕜`; for
  instance, biholomorphisms are diffeomorphisms.
* `Diffeomorph.constSmul`: the diffeomorphism given by a fixed element of a pointwise-smooth
  group action. It sends the identity element to the identity diffeomorphism and products to
  composites (`Diffeomorph.constSmul_one`, `Diffeomorph.constSmul_mul`).
* `Diffeomorph.constSmul_injective`, `Diffeomorph.infinite_of_faithfulSMul`: for a faithful
  action these diffeomorphisms are distinct, so an infinite group acting faithfully gives
  infinitely many diffeomorphisms.
* `TauCeti.contMDiff_smul_of_mem_zpowers`: if an element of finite order acts by a `C^n` map, so
  does every element of the cyclic group it generates.
-/

public section

open scoped ContDiff Manifold

/-- Smooth multiplication makes each left translation smooth. -/
@[to_additive /-- Smooth addition makes each left translation smooth. -/]
instance ContMDiffMul.contMDiffConstSMul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {G : Type*} [Mul G] [TopologicalSpace G] [ChartedSpace H G]
    {n : ℕ∞ω} [ContMDiffMul I n G] : ContMDiffConstSMul I n G G where
  contMDiff_const_smul _ := contMDiff_mul_left

/-- A subobject `s` of a type `G` acting on `M` by `C^n` maps, such as a submonoid, a subgroup or a
submodule of `G`, also acts on `M` by `C^n` maps. -/
@[to_additive /-- A subobject `s` of a type `G` acting additively on `M` by `C^n` maps, such as an
additive submonoid, an additive subgroup or a submodule of `G`, also acts on `M` by `C^n` maps. -/]
instance SetLike.contMDiffConstSMul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {G S : Type*} [SetLike S G] [SMul G M]
    [ContMDiffConstSMul I n G M] (s : S) : ContMDiffConstSMul I n s M where
  contMDiff_const_smul g := contMDiff_const_smul (g : G)

/-! ### Changes of model -/

namespace ContinuousLinearEquiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G M : Type*} [TopologicalSpace M] [ChartedSpace H M] [SMul G M] {n : ℕ∞ω}

end ContinuousLinearEquiv

namespace ContMDiffConstSMul

variable (𝕜 : Type*) {𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E]
  [IsScalarTower 𝕜 𝕜' E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜' E H}
  [I.Boundaryless] {G M : Type*} [TopologicalSpace M] [ChartedSpace H M] [SMul G M] {n : ℕ∞ω}

end ContMDiffConstSMul

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {H : Type*} [TopologicalSpace H]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [Group G] [MulAction G M] {n : ℕ∞ω} [ContMDiffConstSMul I n G M] (g : G)

end Diffeomorph

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {H : Type*} [TopologicalSpace H]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [Group G] [MulAction G M]

end TauCeti
