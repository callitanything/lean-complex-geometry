/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Immersion/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Immersion
import TauCeti.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Topology.OpenPartialHomeomorph.Composition

/-!
# Composing immersions with diffeomorphisms, and immersions into finite dimensions

Mathlib defines `Manifold.IsImmersion` by a normal form in charts — `f` looks like `u ↦ (u, 0)`
for suitable charts of the source and the target — and lists `IsImmersion.comp` as a `TODO` in
`Mathlib/Geometry/Manifold/Immersion.lean`, because a general composite has to combine two
complements and needs the differential to split.

This file settles the special case that is elementary: composing with a **diffeomorphism** on
either side. Nothing has to be recombined, because a diffeomorphism carries charts to charts: if
`φ` is a chart of `M` in the maximal atlas and `e : M' ≃ₘ M` is a diffeomorphism, then `φ ∘ e` is
a chart of `M'` in the maximal atlas, and reading `f ∘ e` in it produces literally the same normal
form that `f` had in `φ`. The same argument on the other side pulls an ambient chart back along
`e⁻¹`. So both composites are immersions with the *same* complement.

Since a diffeomorphism is invertible, every composition rule here is in fact an equivalence, and
each is also stated in `_iff` form. The one-directional statements remain the primitive ones: they
need a manifold structure only on the manifold `e` introduces, whereas the `_iff` forms need one on
both sides, in order to apply the rule to `e.symm` as well.

## Main results

* `Diffeomorph.transOpenPartialHomeomorph_mem_maximalAtlas` (in
  `TauCeti.Geometry.Manifold.PullbackGroupoid`): a diffeomorphism pulls a chart of the maximal
  atlas back to a chart of the maximal atlas. This is the only geometric input.
* `TauCeti.isImmersion_comp_diffeomorph` and Mathlib’s `Manifold.IsImmersion.comp_diffeomorph`,
  together with
  their `Manifold.IsImmersionAt`, `Manifold.IsImmersionAtOfComplement` and
  `Manifold.IsImmersionOfComplement` counterparts and the `_iff` companions of all of them:
  immersions are stable under composition with a diffeomorphism on either side.
* `Diffeomorph.isImmersion`: a diffeomorphism is an immersion.
* `TauCeti.isImmersion_comp_continuousLinearEquiv` and its `Manifold.IsImmersionAt` and
  `Manifold.IsImmersionAtOfComplement` counterparts: precomposing a map on a vector space with a
  continuous linear equivalence `E₀ ≃L E` preserves immersions, although the source model changes
  from `E` to `E₀`.
* `ContinuousLinearMap.HasLeftInverse.isImmersion`: a continuous linear map with a continuous
  linear left inverse is an immersion.
* `TauCeti.isImmersion_prodMkRight_of_extChartAt_eq_zero`: the slice `x ↦ (c, x)` of a product
  `N × M` is an immersion when the preferred chart of `N` at `c` sends `c` to `0`.
* `TauCeti.isImmersion_iff_forall_isImmersionAt`: for a finite-dimensional target model, a map is
  an immersion exactly when it is an immersion at every point.
* `Manifold.IsImmersionAtOfComplement.nonempty_continuousLinearEquiv`,
  `Manifold.IsImmersionAt.nonempty_complement_continuousLinearEquiv`, and
  `Manifold.IsImmersion.nonempty_complement_continuousLinearEquiv`: for a finite-dimensional
  target model, the complement of an immersion is isomorphic to any normed space of the codimension
  (in particular `ℝᵐ⁻ᵏ` for nonempty manifolds modelled on `ℝᵏ` and `ℝᵐ`).
* `Manifold.IsImmersion.of_le`, together with its `Manifold.IsImmersionAt`,
  `Manifold.IsImmersionAtOfComplement`, and `Manifold.IsImmersionOfComplement` counterparts:
  lowering the regularity order preserves immersions.
* `Manifold.IsImmersionAtOfComplement.mem_codChart_source_and_extend_eq`: in the charts of
  immersion data, a point `b` of the source chart is sent by `f` to the point read as
  `h.equiv (b, 0)` in the target chart.
* `Manifold.IsImmersionAt.exists_chart_eq_linearMap`: a continuous immersion of a manifold
  modelled on `E` into a manifold with boundaryless model reads as an injective continuous linear
  map in a chart of its source and a chart of its target of class `C^n` with inverse of class
  `C^n`, inside any given open neighbourhood.
* `IsDiffImmersionAt.mdifferentiableAt_iff_comp`: a map is differentiable at `x` exactly when it
  is continuous at `x` and its composite with a map whose differential at the image point has a
  continuous left inverse, such as an immersion of positive order, is differentiable at `x`.
* `TauCeti.isManifold_of_forall_isImmersionAt`, `Manifold.IsImmersionOfComplement.isManifold`,
  and `Manifold.IsImmersion.isManifold`: a charted space admitting a `C^n` immersion (or pointwise
  `C^n` immersion) is a `C^n` manifold.
* `ContMDiffWithinAt.iff_comp_isImmersionAt`, `ContMDiffOn.iff_comp_isImmersion`, and their
  `OfComplement` counterparts: within-a-set and on-a-set smoothness can be tested after composing
  with an immersion, given continuity in the same sense.
* `Manifold.IsImmersion.tangentMap_injective_iff`: for a `C^n` immersion (`n ≠ 0`),
  `tangentMap I J f` is injective if and only if `f` is injective.

`Manifold.IsImmersion` asks for one complement serving every point, so it is not obviously a
local property; Mathlib's docstring of `Manifold.IsImmersion.isImmersionAt` explains that the
converse of that lemma fails for infinite-dimensional targets. When the target model is
finite-dimensional, every complement of the source model has the same finite dimension, so any
two of them are isomorphic and pointwise immersions assemble to an immersion. This makes being
an immersion local, as needed to glue immersions defined on the pieces of an open cover.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 1, for immersions and their
  behaviour under composition.
-/

public section

noncomputable section

namespace TauCeti

open _root_.Manifold
open scoped _root_.Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P]
  {n : ℕ∞ω} {f : M → N}

section Iff

section Source

variable [IsManifold I n M] [IsManifold I n M']

end Source

section Target

variable [IsManifold J n N] [IsManifold J n P]

end Target

end Iff

/-! ### Changing the model of a vector space source by a linear equivalence -/

section LinearEquiv

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] {g : E → N}

end LinearEquiv

/-! ### Linear maps with a continuous left inverse -/

/-! ### Slices of a product -/

/-! ### Immersions into finite-dimensional models -/

section FiniteDimensional

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E']

/-- For a finite-dimensional target model, being an immersion is a pointwise condition: the
complements at different points are isomorphic, so they can be replaced by a single one. -/
theorem isImmersion_iff_forall_isImmersionAt :
    IsImmersion I J n f ↔ ∀ x, IsImmersionAt I J n f x := by
  refine ⟨fun h x => h.isImmersionAt x, fun h => ?_⟩
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact IsImmersionOfComplement.isImmersion (F := E') fun x => isEmptyElim x
  refine IsImmersionOfComplement.isImmersion (F := (h x₀).complement) fun x => ?_
  obtain ⟨e⟩ := nonempty_continuousLinearEquiv_of_prod_continuousLinearEquiv
    (h x).isImmersionAtOfComplement_complement.equiv
    (h x₀).isImmersionAtOfComplement_complement.equiv
  exact (h x).isImmersionAtOfComplement_complement.trans_F e

end FiniteDimensional

/-! ### Euclidean complements -/

section Euclidean

variable {k m : ℕ} {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin k)) H}
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin m)) G}

end Euclidean

/-! ### Monotonicity in the regularity order -/

section OfLe

variable {m : ℕ∞ω}

end OfLe

/-! ### Points of the source read in the immersion charts -/

/-! ### Injectivity of `tangentMap` -/

/-! ### Charts in which an immersion is linear -/

section LinearChart

open Set Function

variable {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E M₀] [J.Boundaryless] {g : M₀ → N}

end LinearChart

/-! ### Lifting differentiability through a split differential -/

section Lift

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {G' : Type*}
  [TopologicalSpace G'] {J' : ModelWithCorners 𝕜 E'' G'} {N' : Type*} [TopologicalSpace N']
  [ChartedSpace G' N'] {φ : N → N'} {x : M}

end Lift

/-! ### Manifold structure of the source -/

section IsManifold

open OpenPartialHomeomorph

end IsManifold

section CompIsImmersion

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners 𝕜 E'' G'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']

end CompIsImmersion

end TauCeti
