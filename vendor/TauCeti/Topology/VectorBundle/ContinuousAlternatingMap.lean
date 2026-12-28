/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/ContinuousAlternatingMap.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Topology.VectorBundle.Hom
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.Data.Fin.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Composition and paired wedges in alternating-bundle coordinates

Precomposing a fibrewise alternating map with a fibrewise linear map commutes with passing
into bundle coordinates wherever the intermediate trivialization is valid. This identity
allows regularity of pullbacks to be checked on fixed model fibres, without choosing norms
on the original fibres.

In degree one, the identification `ContinuousAlternatingMap.ofSubsingleton` of linear maps with
alternating maps of one variable also commutes with passing into coordinates, with no base-set
hypothesis. This compares regularity of degree-one forms with regularity of sections of the
bundle of fibrewise linear maps.

On valid coefficient trivializations, the paired wedge of two fibrewise alternating maps is
the paired wedge of their coordinates with the pairing expressed in coordinates
(`ContinuousAlternatingMap.inCoordinates_pairedWedge`).

When the codomain is a fixed space, a fibre alternating map read in the trivialization at `x₀`
is precomposed with the inverse, at its base point, of the trivialization of the domain bundle at
`x₀` (`FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd`). This holds everywhere,
with no base-set hypothesis. Conversely, on the base set, the inverse chart sends a model map to
the fibre map whose coordinates it is
(`FiberBundle.compContinuousLinearMap_symm_continuousLinearEquivAt`).

The coordinate maps are Mathlib's `ContinuousAlternatingMap.inCoordinates` and
`ContinuousLinearMap.inCoordinates`.
-/

public section

open Bundle

namespace ContinuousAlternatingMap

variable {𝕜 ι B₁ B₂ B₃ F₁ F₂ F₃ : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B₁] [TopologicalSpace B₂] [TopologicalSpace B₃]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  {V₁ : B₁ → Type*} {V₂ : B₂ → Type*} {V₃ : B₃ → Type*}
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, AddCommGroup (V₃ x)] [∀ x, Module 𝕜 (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂]
  [TopologicalSpace (TotalSpace F₃ V₃)] [FiberBundle F₃ V₃] [VectorBundle 𝕜 F₃ V₃]

section PairedWedge

end PairedWedge

end ContinuousAlternatingMap

namespace FiberBundle

variable {𝕜 ι B F₁ F : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [TopologicalSpace B]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F₁ V)] [FiberBundle F₁ V] [VectorBundle 𝕜 F₁ V]

/-- In the trivialization at `x₀` of the bundle of alternating maps from `V` to a fixed space `F`,
a fibre map `ω` at `x` is precomposed with the inverse, at `x`, of the trivialization of `V` at
`x₀`. -/
@[simp]
theorem trivializationAt_continuousAlternatingMap_apply_snd (x₀ : B) {x : B}
    (ω : V x [⋀^ι]→L[𝕜] F) :
    (trivializationAt (F₁ [⋀^ι]→L[𝕜] F) (fun x ↦ V x [⋀^ι]→L[𝕜] F) x₀ ⟨x, ω⟩).2 =
      ω.compContinuousLinearMap ((trivializationAt F₁ V x₀).symmL 𝕜 x) := by
  ext v
  simp [trivializationAt_continuousAlternatingMap_apply, ContinuousAlternatingMap.inCoordinates]

end FiberBundle
