/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/RegularValue.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Regular points and regular values of maps between manifolds

A point `x` is a *regular point* of a map `f : M → N` between manifolds when the manifold
derivative `mfderiv I J f x` is surjective, and `y : N` is a *regular value* of `f` when every
point of the fibre `f ⁻¹' {y}` is a regular point. A value outside the range of `f` is regular.
These are the points and values at which a mapping degree is counted. Sard's theorem
(`TauCeti.dense_isRegularValue`) says that the regular values of a differentiable map from a
Lindelöf real manifold to a real manifold, both modelled on finite-dimensional spaces of the same
dimension and of class at least `C¹`, are dense.

Read in the extended charts at arbitrary points `x₀` and `y₀` whose sources contain `x` and
`f x`, the point `x` is regular exactly when the Fréchet derivative of the coordinate expression
of `f` within `range I` is surjective. This is how flat statements about critical points transfer
to manifolds, including manifolds with boundary or corners.

## Main definitions

* `TauCeti.IsRegularPoint I J f x`: the manifold derivative of `f` at `x` is surjective.
* `TauCeti.IsRegularValue I J f y`: every point of the fibre of `f` over `y` is regular.

## Main results

* `TauCeti.isRegularValue_iff_notMem_image`: the regular values are the complement of the image
  of the set of non-regular points.
* `TauCeti.IsRegularValue.restrict`: restricting the source to an open subset preserves regular
  values.
* `TauCeti.isRegularValue_restrict_of_forall_isRegularPoint`: every value of the restriction of a
  map to an open set of regular points is a regular value.
* `TauCeti.IsRegularValue.comp`: precomposing with a map regular on the fibre preserves regular
  values.
* `TauCeti.exists_isRegularValue_forall_mem_Ioo`: a continuous real function on a compact
  manifold takes all its values strictly between two regular values.
* `TauCeti.isRegularPoint_iff_surjective_fderivWithin`: regularity read in arbitrary charts.
* `TauCeti.isRegularPoint_iff_surjective_fderiv_extChartAt`: the same on a boundaryless source,
  with the Fréchet derivative of the coordinate expression.
* `TauCeti.isRegularPoint_iff_surjective_fderiv`: for maps between normed spaces, regularity is
  surjectivity of the Fréchet derivative.
* `TauCeti.isRegularPoint_iff_injective_mfderiv`: between models of the same finite dimension,
  regularity is injectivity of the manifold derivative.
* `TauCeti.isRegularPoint_iff_isInvertible_mfderiv`: between models of the same finite dimension
  over a complete field, regularity is invertibility of the manifold derivative.
* `TauCeti.isRegularPoint_comp_iff`: a composite of differentiable maps is regular exactly when
  the derivative of the outer map sends the tangent image of the inner map onto the target; in
  particular the outer map is then regular (`TauCeti.IsRegularPoint.of_comp`).
* `TauCeti.isRegularPoint_of_comp_eventuallyEq_id`: a point of a differentiable local right
  inverse of a map is a regular point of the map.
* `IsLocalDiffeomorphAt.isRegularPoint`, `IsLocalDiffeomorph.isRegularValue`: a local
  diffeomorphism is regular at every point, so every value of a local diffeomorphism is regular.
* `TauCeti.isRegularPoint_snd`: the second projection of a product is regular everywhere.
* `ContinuousLinearEquiv.comp_isRegularPoint_iff`, `ContinuousLinearEquiv.comp_isRegularValue_iff`:
  postcomposing a map into a normed space with a continuous linear equivalence preserves regular
  points and regular values.
* `IsLocalDiffeomorphAt.isRegularPoint_comp_iff`, `IsLocalDiffeomorph.isRegularValue_comp_iff`,
  `Diffeomorph.isRegularPoint_comp_iff`, `Diffeomorph.isRegularValue_comp_iff`: precomposing
  with a `C^n` local diffeomorphism (surjective, for regular values) or diffeomorphism (`n ≠ 0`)
  preserves regular points and regular values.
* `IsLocalDiffeomorph.isRegularValue_comp`: a regular value stays regular after precomposing with
  a `C^n` local diffeomorphism (`n ≠ 0`), surjective or not.
* `TauCeti.isRegularPoint_transContinuousLinearEquiv_left_iff`,
  `TauCeti.isRegularValue_transContinuousLinearEquiv_left_iff`: continuous linear changes of
  source model coordinates preserve regular points and regular values.
* `TauCeti.IsRegularPoint.mdifferentiableAt`: a map into a normed space is differentiable at its
  regular points.
* `TauCeti.range_mfderiv_le_ker_mfderiv_of_eventually_eq`: a map into a level set `f ⁻¹' {y}`
  near a point has tangent images there in the kernel of the derivative of `f`.
* `TauCeti.IsRegularPoint.finrank_ker_mfderiv_add_finrank` and
  `TauCeti.IsRegularPoint.range_mfderiv_eq_ker_mfderiv`: at a regular point the kernel of the
  derivative has codimension the dimension of the target, and it is the tangent image of every
  immersion into the level from a manifold of that dimension.
* `TauCeti.IsRegularPoint.surjective_fderiv_comp_extChartAt_symm`,
  `TauCeti.IsRegularPoint.finrank_ker_fderiv_comp_extChartAt_symm_add_finrank` and
  `TauCeti.IsRegularPoint.finrank_ker_fderiv_comp_extChartAt_symm`: on a boundaryless manifold, at
  a regular point of a map into a normed space the derivative in the preferred extended chart is
  surjective, with kernel of codimension the dimension of the target, so of codimension one for
  scalar functions.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 4 (regular points and values) and Theorem 6.10 (Sard).
-/

public section

open Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N} {x : M} {y : N}

variable (I J) in
/-- A point `x` is a regular point of `f` when the manifold derivative of `f` at `x` is
surjective. Where `f` is not differentiable its manifold derivative is `0`, so such a point is
regular only when the model of the target is the zero space. -/
def IsRegularPoint (f : M → N) (x : M) : Prop :=
  Surjective (mfderiv I J f x)

variable (I J) in
/-- A value `y` is a regular value of `f` when every point of the fibre of `f` over `y` is a
regular point. In particular every value outside the range of `f` is regular. -/
def IsRegularValue (f : M → N) (y : N) : Prop :=
  ∀ x, f x = y → IsRegularPoint I J f x

theorem isRegularPoint_iff : IsRegularPoint I J f x ↔ Surjective (mfderiv I J f x) :=
  Iff.rfl

theorem isRegularValue_iff : IsRegularValue I J f y ↔ ∀ x, f x = y → IsRegularPoint I J f x :=
  Iff.rfl

/-- A value outside the range of `f` is a regular value. -/
theorem isRegularValue_of_notMem_range (hy : y ∉ range f) : IsRegularValue I J f y :=
  fun x hx ↦ (hy ⟨x, hx⟩).elim

/-- Read in the extended charts at `x₀` and `y₀`, whose sources contain `x` and `f x`, a point
`x` at which `f` is differentiable is regular exactly when the Fréchet derivative within
`range I` of the coordinate expression of `f` is surjective at the chart image of `x`. The charts
need not be centred at `x` and `f x`. -/
theorem isRegularPoint_iff_surjective_fderivWithin [IsManifold I 1 M] [IsManifold J 1 N]
    {x₀ : M} {y₀ : N} (hf : MDifferentiableAt I J f x) (hx : x ∈ (chartAt H x₀).source)
    (hfx : f x ∈ (chartAt H' y₀).source) :
    IsRegularPoint I J f x ↔ Surjective (fderivWithin 𝕜
      (extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) (range I) (extChartAt I x₀ x)) := by
  have hx' : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hfx' : f x ∈ (extChartAt J y₀).source := by rwa [extChartAt_source]
  have hmem : extChartAt I x₀ x ∈ range I :=
    extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hx')
  rw [(hf.hasMFDerivAt.hasFDerivWithinAt_of_mem_source hx hfx).fderivWithin
    (I.uniqueDiffOn _ hmem)]
  -- Both chart derivatives are invertible, so they do not affect surjectivity. The coercion of a
  -- composite of continuous linear maps is the composite of their coercions.
  obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := J) hfx'
  obtain ⟨B, hB⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := I)
    ((extChartAt I x₀).map_source hx')
  rw [← hA, ← hB, isRegularPoint_iff]
  exact ((EquivLike.comp_surjective _ A).trans (EquivLike.surjective_comp B _)).symm

/-- For a map into a normed space, regularity is surjectivity of the vector-valued manifold
derivative. The canonical target tangent-space identification preserves surjectivity. -/
theorem isRegularPoint_iff_surjective_mvfderiv {g : M → E'} :
    IsRegularPoint I 𝓘(𝕜, E') g x ↔ Surjective (mvfderiv I g x) := by
  rw [isRegularPoint_iff]
  symm
  simpa only [mvfderiv, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe] using
    EquivLike.comp_surjective (mfderiv I 𝓘(𝕜, E') g x) (NormedSpace.fromTangentSpace (g x))

/-- For a scalar function, regularity is equivalent to a nonzero differential, read in the
scalar field using `mvfderiv`. No differentiability hypothesis is needed. -/
theorem isRegularPoint_iff_mvfderiv_ne_zero {g : M → 𝕜} :
    IsRegularPoint I 𝓘(𝕜) g x ↔ mvfderiv I g x ≠ 0 := by
  rw [isRegularPoint_iff_surjective_mvfderiv, ContinuousLinearMap.surjective_iff_ne_zero]

section Composition

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] {g : P → M} {p : P}

end Composition

section Level

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] {g : P → M}

variable [FiniteDimensional 𝕜 E]

end Level

section Boundaryless

variable [I.Boundaryless]

/-- On a boundaryless source, read in the extended charts at `x₀` and `y₀`, whose sources contain
`x` and `f x`, a point `x` at which `f` is differentiable is regular exactly when the Fréchet
derivative of the coordinate expression of `f` is surjective at the chart image of `x`. -/
theorem isRegularPoint_iff_surjective_fderiv_extChartAt [IsManifold I 1 M] [IsManifold J 1 N]
    {x₀ : M} {y₀ : N} (hf : MDifferentiableAt I J f x) (hx : x ∈ (chartAt H x₀).source)
    (hfx : f x ∈ (chartAt H' y₀).source) :
    IsRegularPoint I J f x ↔ Surjective (fderiv 𝕜
      (extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x)) := by
  simpa only [I.range_eq_univ, fderivWithin_univ] using
    isRegularPoint_iff_surjective_fderivWithin hf hx hfx

end Boundaryless

/-- On a compact manifold, a continuous real function `f` has bounds `a ≤ b` with `a < f x < b`
for every `x`. Lying outside the range of `f`, both are regular values, and the band `f⁻¹[a, b]`
is all of `M`. -/
theorem exists_isRegularValue_forall_mem_Ioo {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [CompactSpace M] {f : M → ℝ} (hf : Continuous f) :
    ∃ a b : ℝ, a ≤ b ∧ IsCompact (f ⁻¹' Icc a b) ∧ IsRegularValue I 𝓘(ℝ) f a ∧
      IsRegularValue I 𝓘(ℝ) f b ∧ ∀ x, f x ∈ Ioo a b := by
  obtain ⟨l, hl⟩ := (isCompact_range hf).bddBelow
  obtain ⟨t, ht⟩ := (isCompact_range hf).bddAbove
  have ha (x : M) : l - 1 < f x := by linarith [hl (mem_range_self x)]
  have hb (x : M) : f x < max (t + 1) (l - 1) :=
    lt_max_of_lt_left (by linarith [ht (mem_range_self x)])
  exact ⟨l - 1, max (t + 1) (l - 1), le_max_right _ _, (isClosed_Icc.preimage hf).isCompact,
    isRegularValue_of_notMem_range fun ⟨x, hx⟩ ↦ (ha x).ne' hx,
    isRegularValue_of_notMem_range fun ⟨x, hx⟩ ↦ (hb x).ne hx, fun x ↦ ⟨ha x, hb x⟩⟩

section LocalDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M']
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω}

end LocalDiffeomorph

end TauCeti
