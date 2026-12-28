/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Homotopy/Homotopic/Rel.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Homotopy.Basic

/-!
# Shrinking the fixed set of a relative homotopy, and pointed homotopy

A homotopy relative to a set `S` fixes every point of `S` at all times, so it is also a homotopy
relative to every subset of `S`. This lets relative homotopies obtained relative to different sets
be composed relative to a common subset. Precomposed with a map `e`, it is a homotopy relative to
the preimage `e ⁻¹' S`, with a converse when `e` is a homeomorphism, and composites of relative
homotopies are again relative homotopies.

Homotopy relative to a single point is pointed homotopy: it is an equivalence relation on the
pointed maps `(Y, y₀) → (X, x)`, whose classes are the pointed homotopy classes of maps.

## Main declarations

* `ContinuousMap.HomotopyRel.mono`: a homotopy relative to `S` as a homotopy relative to `T ⊆ S`.
* `ContinuousMap.HomotopicRel.mono`: maps homotopic relative to `S` are homotopic relative to
  every `T ⊆ S`.
* `ContinuousMap.HomotopyRel.precomp`, `ContinuousMap.HomotopicRel.precomp`: precomposing a
  homotopy relative to `S` with `e` gives a homotopy relative to `e ⁻¹' S`.
* `ContinuousMap.homotopicRel_comp_homeomorph_iff`, `ContinuousMap.homotopic_comp_homeomorph_iff`:
  precomposing with a homeomorphism `e` identifies homotopy relative to `e ⁻¹' S` with homotopy
  relative to `S`, and free homotopy of precomposed maps with free homotopy.
* `Homeomorph.homotopicQuotientCongr`: post-composition with a homeomorphism is a bijection of
  free homotopy classes.
* `ContinuousMap.HomotopicRel.comp`: relative homotopies compose.
* `ContinuousMap.HomotopicRel.comp_id`: self-maps homotopic to the identity relative to `S` are
  closed under composition.
* `ContinuousMap.HomotopicRel.mapsTo_self`: a self-map homotopic to the identity relative to `S`
  maps `S` into itself.
* `TauCeti.homotopicSetoid` and `TauCeti.pointedHomotopySetoid`: free homotopy on `C(X, Y)` and
  pointed homotopy on pointed maps, packaged as setoids.
-/

public section

open unitInterval

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f₀ f₁ : C(X, Y)} {S T : Set X}

/-- A homotopy relative to `S` is a homotopy relative to every subset of `S`. -/
def HomotopyRel.mono (F : HomotopyRel f₀ f₁ S) (hTS : T ⊆ S) : HomotopyRel f₀ f₁ T where
  toFun := F
  continuous_toFun := F.continuous
  map_zero_left := F.apply_zero
  map_one_left := F.apply_one
  prop' t _ hx := F.prop t _ (hTS hx)

/-- Maps homotopic relative to `S` are homotopic relative to every subset of `S`. -/
theorem HomotopicRel.mono (h : HomotopicRel f₀ f₁ S) (hTS : T ⊆ S) : HomotopicRel f₀ f₁ T :=
  h.map (·.mono hTS)

variable {x : X} {y : Y}

variable {W : Type*} [TopologicalSpace W]

end ContinuousMap

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

end TauCeti
