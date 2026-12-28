/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/MFDeriv/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Basic facts about manifold derivatives

This file collects general facts about `mfderiv` that need nothing beyond Mathlib's basic
manifold-derivative API and the derivatives of extended charts.

## Main results

* `TauCeti.mfderiv_comp_of_apply_eq_self`: the chain rule at a fixed point `f x = x` of the
  inner map, with both derivatives taken at `x`, so no cast between `T_(f x) M` and `T_x M` is
  needed.
* `TauCeti.mfderiv_apply_mfderiv_of_apply_eq_self_of_eventuallyEq`: if `f ∘ φ = R ∘ f` near a
  fixed point `x` of `φ`, with `R` continuous linear, then `df_x ∘ dφ_x = R ∘ df_x`.
* `HasMFDerivAt.iterate`: the chain rule for iterates at a fixed point, `d(f^[n])_x = (df_x) ^ n`.
* `TauCeti.mdifferentiableAt_iterate`: if `f` is differentiable at the first `n` points of the
  orbit of `x`, then `f^[n]` is differentiable at `x`.
* `TauCeti.surjective_mfderiv_id`: the identity map has surjective differential.
* `TauCeti.mfderiv_injective_of_leftInverse`: a map with a left inverse differentiable along its
  image has injective derivative.
* `TauCeti.mfderiv_apply_mfderiv_of_eventuallyEq_comp`: if `Φ ∘ Ψ = κ` near `x`, then `dΦ` takes
  `dΨ(u)` to `dκ(u)`.
* `MDifferentiableAt.mfderiv_apply_mfderiv_of_eventuallyEq_id`,
  `MDifferentiableAt.surjective_mfderiv_of_eventuallyEq_id`: if `g ∘ f =ᶠ[𝓝 x] id`, then
  `dg_(f x) (df_x v) = v` and `dg_(f x)` is surjective.
* `TauCeti.surjective_mfderiv_of_comp_eq`: a map `k` with `i₂ ∘ k = π ∘ j` along immersions `i₁`,
  `i₂` has surjective derivative when `dπ` is surjective and every tangent vector whose image under
  `dπ` is tangent to the image of `i₂` is carried by `di₁` into the image of `d(i₁ ∘ j)`.
* `TauCeti.mfderiv_comp_const_add_smul_apply`: the chain rule for the affine reparametrization
  `w ↦ c + ε • w` of a map from a normed space, `d(u(c + ε •))_w = ε • du_(c + ε • w)`, with no
  differentiability hypothesis.
* `TauCeti.finiteDimensional_of_injective_mfderiv`: a map into a finite-dimensional manifold
  whose differential is injective at some point has a finite-dimensional source model.
* `TauCeti.injective_mfderiv_of_injective_mfderiv_comp`: if `d(g ∘ f)_x` is injective and `f`, `g`
  are differentiable at `x`, `f x`, then `df_x` is injective.
* `TauCeti.injective_mfderiv_comp`: if `df_x` and `dg_(f x)` are injective, so is `d(g ∘ f)_x`.
* `TauCeti.range_mfderiv_comp`: the range of `d(g ∘ f)_x` is the image under `dg_(f x)` of the
  range of `df_x`.
* `TauCeti.mfderiv_comp_eq_zero_iff_of_injective`: if `dg_(f x)` is injective, `d(g ∘ f)_x`
  vanishes exactly when `df_x` does.
* `TauCeti.mfderiv_ne_zero_of_injective`: an injective differential out of a manifold with a
  nontrivial model space is nonzero.
* `TauCeti.injective_mfderiv_of_eventuallyEq_comp_extChartAt`: a map agreeing near `x` with
  `g ∘ extChartAt I x` has injective differential at `x` when `g` does at the chart image of `x`.
-/

public section

open scoped Manifold Topology

namespace TauCeti

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] {x : M}

section EventuallyEqId

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N]

end EventuallyEqId

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N] in
/-- A map into a finite-dimensional manifold whose differential is injective at some point has a
finite-dimensional model space. -/
theorem finiteDimensional_of_injective_mfderiv {f : M → N}
    (hinj : Function.Injective (mfderiv I J f x)) : FiniteDimensional 𝕜 E := by
  have : FiniteDimensional 𝕜 (TangentSpace I x) :=
    Module.Finite.of_injective (mfderiv I J f x).toLinearMap hinj
  exact (tangentSpaceCastModel I x).toLinearEquiv.finiteDimensional

section Comp

variable {E' H' N E'' H'' P : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [TopologicalSpace H'']
  {K : ModelWithCorners 𝕜 E'' H''} [TopologicalSpace P] [ChartedSpace H'' P]

end Comp

end TauCeti
