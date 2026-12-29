/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/Section.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.VectorBundle.Basic

import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Continuous sections of vector bundles and partitions of unity

This file develops the arithmetic of continuous sections of a topological vector bundle and uses
it to glue local sections along a partition of unity.

A section `s : Π x, E x` is continuous when `x ↦ TotalSpace.mk' F x (s x)` is continuous.
Over the base set of a trivialization `e`, this is equivalent to continuity of the coordinate
function `x ↦ (e ⟨x, s x⟩).2` (`Bundle.Trivialization.continuousAt_section_iff` and
`Bundle.Trivialization.continuousOn_section_iff`), with no atlas or linearity assumption on `e`.
Sums, finite sums, scalar multiples by continuous functions and locally finite sums of continuous
sections are continuous (`ContinuousAt.add_section`, `ContinuousAt.smul_section`,
`ContinuousAt.sum_section`, `Continuous.finsum_section_of_locallyFinite`; for global scalar
multiples use `Continuous.smul_totalSpace`), and a function with
closed support inside an open set multiplies a section continuous on that set into a globally
continuous section (`ContinuousOn.smul_section_of_tsupport`). For global continuity of
fibrewise sums and differences along a varying base map from another space, use
`Continuous.add_totalSpace` and `Continuous.sub_totalSpace`.
The continuous sections form `TauCeti.VectorBundle.continuousSectionsSubmodule`.

A linear trivialization reconstructs a section from arbitrary model coordinates by
`Bundle.Trivialization.sectionFromCoordinates`, with the two coordinate inverse laws on its base
set. This construction is purely topological and requires no manifold structure.

The main result, `TauCeti.exists_continuous_section_forall_mem_convex_of_local`, is the bundle form
of `exists_continuous_forall_mem_convex_of_local`: over a normal paracompact base, if convex
fibrewise conditions can be met by sections that are continuous near each point, then they are met
by a single global continuous section. This is how continuous fibre metrics, and other
fibrewise-convex structures on bundles over paracompact bases, are constructed.
Its affine counterpart `TauCeti.exists_continuous_section_map_eq_of_local` solves a fibrewise
linear equation `A x (s x) = c x` globally once it is solvable locally; it applies to bundles over
any normed `ℝ`-algebra, in particular to complex bundles. Local solutions can be built from
single vectors with `FiberBundle.continuousOn_extend`: Mathlib's extension `FiberBundle.extend` of
a vector of a fibre is a section continuous near its base point.

The statements and proofs are the continuous counterparts of Mathlib's smooth section API
`ContMDiffWithinAt.add_section`, `ContMDiffOn.smul_section_of_tsupport` and
`exists_contMDiffSection_forall_mem_convex_of_local`.
-/

public section

open Bundle Filter Function Set
open scoped Topology

namespace Bundle.Trivialization

variable {B F : Type*} [TopologicalSpace B] [TopologicalSpace F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] (e : Trivialization F (π F E)) {s : ∀ x, E x}

end Bundle.Trivialization

section MovingBase

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]

variable {Y : Type*} [TopologicalSpace Y] {b : Y → B} {s t : ∀ y, E (b y)}
  {u : Set Y} {y₀ : Y}

end MovingBase

section MovingBaseSub

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]

variable {Y : Type*} [TopologicalSpace Y] {b : Y → B} {s t : ∀ y, E (b y)}
  {u : Set Y} {y₀ : Y}

end MovingBaseSub

section Operations

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {f : B → 𝕜} {s t : ∀ x, E x} {u : Set B} {x₀ : B}

variable {ι : Type*} {t : ι → ∀ x, E x}

omit [VectorBundle 𝕜 F E] in
/-- The section with constant coordinates `v` in a linear trivialization `e` is continuous on the
base set of `e`. -/
theorem Bundle.Trivialization.continuousOn_mk_symmL (e : Trivialization F (π F E))
    [e.IsLinear 𝕜] (v : F) :
    ContinuousOn (fun x ↦ TotalSpace.mk' F x (e.symmL 𝕜 x v)) e.baseSet :=
  (e.continuousOn_symm_prodMk_left (v := v)).congr fun x hx ↦ by
    rw [e.symmL_apply hx]
    exact e.mk_symm hx v

namespace TauCeti.VectorBundle

variable (𝕜 F E)

end TauCeti.VectorBundle

end Operations

namespace FiberBundle

variable {B : Type*} (F : Type*) [TopologicalSpace B] [TopologicalSpace F] {E : B → Type*}
  [∀ x, Zero (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E]

end FiberBundle

namespace TauCeti

section ConvexGluing

variable {B F : Type*} [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

end ConvexGluing

section AffineGluing

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {G : B → Type*} [∀ x, AddCommMonoid (G x)] [∀ x, Module 𝕜 (G x)]

end AffineGluing

end TauCeti

namespace Bundle.Trivialization

variable {𝕜 M F : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V]
  (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)) [e.IsLinear 𝕜]

end Bundle.Trivialization
