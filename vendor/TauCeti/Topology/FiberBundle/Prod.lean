/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/FiberBundle/Prod.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.FiberBundle.Constructions

/-!
# The fibrewise product as a closed relation

The total space of a fibrewise product has the topology induced from the product of total
spaces, so a map into it is continuous exactly when its two components are
(`FiberBundle.Prod.continuous_iff`); for a sum `Trivial B F₁ ×ᵇ E₂` with a trivial bundle, the
trivial component may be read as a map to `F₁` (`FiberBundle.Prod.continuous_trivial_prod_iff`).
Each component depends continuously on a vector. Its image consists exactly of pairs with equal
base points. Over a Hausdorff base this gives a closed embedding, useful for properness of bundle
actions. The induced topology also gives `Continuous.whitneySum_exchange` for exchanges of
fibrewise products.
-/

public section

open Bundle Set

namespace FiberBundle.Prod

variable {B F₁ F₂ : Type*} {E₁ : B → Type*} {E₂ : B → Type*}
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]

/-- **Continuity into a fibrewise product**: a map into the total space of `E₁ ×ᵇ E₂` is continuous
exactly when its two components, read in the total spaces of `E₁` and `E₂`, are. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z]
    {f : Z → TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)} :
    Continuous f ↔ Continuous (fun z ↦ (⟨(f z).proj, (f z).snd.1⟩ : TotalSpace F₁ E₁)) ∧
      Continuous (fun z ↦ (⟨(f z).proj, (f z).snd.2⟩ : TotalSpace F₂ E₂)) :=
  (isInducing_diag F₁ E₁ F₂ E₂).continuous_iff.trans continuous_prodMk

section

variable {X FE FA FC FV FW : Type*}
  {D A C V' W : X → Type*}
  [TopologicalSpace (TotalSpace FE D)] [TopologicalSpace (TotalSpace FA A)]
  [TopologicalSpace (TotalSpace FC C)] [TopologicalSpace (TotalSpace FV V')]
  [TopologicalSpace (TotalSpace FW W)]

end

end FiberBundle.Prod
