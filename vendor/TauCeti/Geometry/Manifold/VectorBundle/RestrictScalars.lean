/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/RestrictScalars.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
public import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart

/-!
# Restricting scalars of smooth vector bundles

Let `𝕜'` be a normed algebra over `𝕜`. A `C^n` vector bundle over `𝕜'` on a manifold
modelled on a boundaryless model `IB` over `𝕜'` is a `C^n` vector bundle over `𝕜` on the
same manifold modelled on `IB.restrictScalars 𝕜`, with the same fibres and trivialization
atlas. In particular, a holomorphic vector bundle is a smooth real vector bundle on the
underlying real manifold. The result does not require finite rank.

`ContMDiffVectorBundle.restrictScalars` supplies this forgetful operation on Mathlib's
existing mixin, using `VectorBundle.restrictScalars` for its topological vector bundle,
and `ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf` specialises it to the
self-modelled base `𝓘(𝕜', EB)`, whose restriction is `𝓘(𝕜, EB)`.
The coordinate changes are identified by
`Bundle.Trivialization.restrictScalars_coordChangeL`. Smoothness follows by composing
the scalar-restricted operator-valued transition function with the continuous linear
map `ContinuousLinearMap.restrictScalarsL`. Correspondingly, `ContMDiffSection.restrictScalars`
regards a `C^n` section over `𝕜'` as a `C^n` section over `𝕜`; for instance, a holomorphic
section is smooth.
For a vector-bundle core whose transitions are `C^n` over the smaller field, the scalar-restricted
bundle `VectorBundleCore.vectorBundleRestrictScalars` is a `C^n` vector bundle
(`VectorBundleCore.contMDiffVectorBundle_restrictScalars_of_contMDiffOn_coordChange`).

The groupoid inclusion `TauCeti.contMDiffFiberwiseLinear_le_restrictScalars` also shows
that every compatible complex-linear bundle chart remains compatible over the smaller
field. It applies to the maximal atlas, rather than only the designated trivializations.

Conversely, a complex vector bundle over a real manifold whose underlying real bundle is `C^n`
has `C^n` complex coordinate changes, as maps into the complex-linear operators of the model fibre
(`contMDiffOn_coordChangeL_complex`): each is the complex-linear part
(`ContinuousLinearMap.complexLinearPartL`) of the real coordinate change.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Section 2.2, for holomorphic
  vector bundles and their underlying smooth bundles.
* Norman Steenrod, *The Topology of Fibre Bundles*, Part I, §§2–3, for linear
  coordinate changes.
-/

public section

open Bundle Set
open scoped Manifold ContDiff

variable {𝕜 𝕜' B EB F : Type*} [NontriviallyNormedField 𝕜]
  [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [NormedSpace 𝕜' EB]
  [IsScalarTower 𝕜 𝕜' EB] [TopologicalSpace B] [ChartedSpace EB B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F] {n : ℕ∞ω}

namespace TauCeti

end TauCeti

namespace ContMDiffVectorBundle

variable (𝕜) in
/-- A `C^n` vector bundle over `𝕜'` on a manifold modelled on a boundaryless model `IB` over
`𝕜'` is a `C^n` vector bundle over `𝕜`, for the scalar-restricted bundle structure
`VectorBundle.restrictScalars 𝕜 𝕜' F E`, on the same manifold modelled on
`IB.restrictScalars 𝕜`. -/
theorem restrictScalars {HB B' : Type*} [TopologicalSpace HB] [TopologicalSpace B']
    [ChartedSpace HB B'] {IB : ModelWithCorners 𝕜' EB HB} [IB.Boundaryless] {E : B' → Type*}
    [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, Module 𝕜' (E b)]
    [∀ b, IsScalarTower 𝕜 𝕜' (E b)] [TopologicalSpace (TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle 𝕜' F E]
    (h : ContMDiffVectorBundle n F E IB) :
    letI := VectorBundle.restrictScalars 𝕜 𝕜' F E
    ContMDiffVectorBundle n F E (IB.restrictScalars 𝕜) := by
  let := VectorBundle.restrictScalars 𝕜 𝕜' F E
  constructor
  intro e e' _ _
  have hc := (h.contMDiffOn_coordChangeL e e').restrictScalars 𝕜
  rw [modelWithCornersSelf_restrictScalars] at hc
  have hf := (ContinuousLinearMap.restrictScalarsL 𝕜' F F 𝕜 𝕜).contMDiff.comp_contMDiffOn hc
  exact hf.congr fun b _ ↦ (Trivialization.restrictScalars_coordChangeL 𝕜 𝕜' e e').symm

variable {E : B → Type*} [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]
  [∀ b, Module 𝕜' (E b)] [∀ b, IsScalarTower 𝕜 𝕜' (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle 𝕜' F E]

variable (𝕜) in
/-- A `C^n` vector bundle over a field extension, on a manifold modelled on `𝓘(𝕜', EB)`, is a
`C^n` vector bundle over the smaller field on the same manifold modelled on `𝓘(𝕜, EB)`, with
the same fibre bundle. In particular, a holomorphic vector bundle has an underlying smooth real
vector bundle. -/
theorem restrictScalars_modelWithCornersSelf
    (h : ContMDiffVectorBundle n F E 𝓘(𝕜', EB)) :
    letI := VectorBundle.restrictScalars 𝕜 𝕜' F E
    ContMDiffVectorBundle n F E 𝓘(𝕜, EB) := by
  simpa only [modelWithCornersSelf_restrictScalars] using h.restrictScalars 𝕜

end ContMDiffVectorBundle

namespace VectorBundleCore

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  (Z : VectorBundleCore 𝕜' M F ι)

attribute [local instance low] moduleFiberRestrictScalars vectorBundleRestrictScalars
attribute [local instance] scalarTowerFiberRestrictScalars

end VectorBundleCore

namespace ContMDiffSection

variable {HB B' : Type*} [TopologicalSpace HB] [TopologicalSpace B'] [ChartedSpace HB B']
  {IB : ModelWithCorners 𝕜' EB HB} [IB.Boundaryless] {E' : B' → Type*}
  [TopologicalSpace (TotalSpace F E')] [∀ b, TopologicalSpace (E' b)] [FiberBundle F E']

end ContMDiffSection

section ComplexOverReal

end ComplexOverReal
