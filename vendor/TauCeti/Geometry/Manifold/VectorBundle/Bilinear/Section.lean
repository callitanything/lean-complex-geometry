/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Bilinear/Section.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.LinearAlgebra.Projection
public import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# `C^n` bilinear fields

Pairing two `C^n` sections with a `C^n` bilinear field gives a `C^n` function
(`ContMDiffWithinAt.clm_bundle_apply₂_trivial` and its variant on a set). Interchanging the two
inputs of a `C^n` family of bilinear bundle maps, over any base map and within a set, preserves
its regularity (`ContMDiffWithinAt.clm_bundle_flip`, with the variants `ContMDiffAt.clm_bundle_flip`
and `ContMDiff.clm_bundle_flip`); this permits contraction of a smooth tensor
in any input slot. Precomposing both inputs of a `C^n` bilinear field with a `C^n` field of
continuous linear maps gives a `C^n` bilinear field (`ContMDiff.bilinearComp_bundle`).

In particular the transpose of a `C^n` bilinear field is `C^n`. When two is nonzero in the
scalar field, averaging a field with its transpose defines a linear projection onto the symmetric
`C^n` sections. Over the reals this provides a linear ambient space for `C^n` Riemannian metrics,
without choosing an inner product on the original bundle fibres.

The construction uses Mathlib's `ContMDiffSection` of the iterated hom bundle. In bundle
coordinates transposition is the fixed continuous linear isometry
`ContinuousLinearMap.flipₗᵢ`; in particular preservation of regularity is valid in boundary
charts as well.
The pairing, flip and composition constructions need no compactness or finite-dimensionality.
The fibres are topological vector spaces isomorphic to the normed model fibre and need not carry
chosen norms.

Conversely, when the model fibre is finite-dimensional, a field of bilinear maps is `C^n` as soon
as it pairs `C^n` sections to `C^n` functions
(`TauCeti.Manifold.contMDiffAt_bilinearField_of_apply₂`); this builds a `C^n` bilinear section
from a fibrewise formula.
-/

public section

noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]

section BaseMap

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {V₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {V₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {n : ℕ∞ω} {b : M → B} {s : Set M} {x : M}

/-- Pairing two `C^n` sections with a `C^n` bilinear field, over a base map `b`, gives a `C^n`
function, within a set at a point. -/
theorem ContMDiffWithinAt.clm_bundle_apply₂_trivial
    {β : ∀ x : M, V₁ (b x) →L[𝕜] V₂ (b x) →L[𝕜] G} {U : ∀ x : M, V₁ (b x)}
    {W : ∀ x : M, V₂ (b x)}
    (hβ : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂ →L[𝕜] G)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂ →L[𝕜] G)
        (E := fun z ↦ V₁ z →L[𝕜] V₂ z →L[𝕜] G) (b y) (β y)) s x)
    (hU : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁)) n (fun y ↦ TotalSpace.mk' F₁ (b y) (U y)) s x)
    (hW : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₂)) n (fun y ↦ TotalSpace.mk' F₂ (b y) (W y)) s x) :
    ContMDiffWithinAt IM 𝓘(𝕜, G) n (fun y ↦ β y (U y) (W y)) s x :=
  (contMDiffWithinAt_totalSpace_iff.mp (hβ.clm_bundle_apply₂ (F₃ := G)
    (E₃ := Bundle.Trivial B G) hU hW)).2

/-- Pairing two `C^n` sections with a `C^n` bilinear field, over a base map `b`, gives a `C^n`
function on a set. -/
theorem ContMDiffOn.clm_bundle_apply₂_trivial
    {β : ∀ x : M, V₁ (b x) →L[𝕜] V₂ (b x) →L[𝕜] G} {U : ∀ x : M, V₁ (b x)}
    {W : ∀ x : M, V₂ (b x)}
    (hβ : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂ →L[𝕜] G)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂ →L[𝕜] G)
        (E := fun z ↦ V₁ z →L[𝕜] V₂ z →L[𝕜] G) (b y) (β y)) s)
    (hU : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₁)) n (fun y ↦ TotalSpace.mk' F₁ (b y) (U y)) s)
    (hW : ContMDiffOn IM (IB.prod 𝓘(𝕜, F₂)) n (fun y ↦ TotalSpace.mk' F₂ (b y) (W y)) s) :
    ContMDiffOn IM 𝓘(𝕜, G) n (fun y ↦ β y (U y) (W y)) s :=
  fun y hy ↦ (hβ y hy).clm_bundle_apply₂_trivial (hU y hy) (hW y hy)

section Flip

variable {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  {V₃ : B → Type*} [TopologicalSpace (TotalSpace F₃ V₃)]
  [∀ x, TopologicalSpace (V₃ x)] [∀ x, AddCommGroup (V₃ x)] [∀ x, Module 𝕜 (V₃ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul 𝕜 (V₃ x)]
  [FiberBundle F₃ V₃] [VectorBundle 𝕜 F₃ V₃]
  [∀ x, IsNormableSpace 𝕜 (V₁ x)] [∀ x, IsNormableSpace 𝕜 (V₂ x)]
  [∀ x, IsNormableSpace 𝕜 (V₃ x)]
  {A : ∀ x, V₁ (b x) →L[𝕜] V₂ (b x) →L[𝕜] V₃ (b x)}

end Flip

end BaseMap

section SingleBundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {n : ℕ∞ω}

namespace TauCeti.Manifold

variable [NeZero (2 : 𝕜)]

end TauCeti.Manifold

section BilinearComp

variable [∀ x, IsNormableSpace 𝕜 (V x)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {W : B → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W] [∀ x, IsNormableSpace 𝕜 (W x)]

end BilinearComp

/-! ### Regularity of a bilinear field from its pairings -/

section FiniteDimensional

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

namespace TauCeti.Manifold

end TauCeti.Manifold

end FiniteDimensional

end SingleBundle
