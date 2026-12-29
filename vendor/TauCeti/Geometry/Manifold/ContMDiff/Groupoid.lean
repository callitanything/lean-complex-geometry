/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/ContMDiff/Groupoid.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.LocalInvariantProperties

/-!
# The groupoid of `C^n` local diffeomorphisms of a manifold

For a manifold `X` modelled on `I`, the open partial homeomorphisms `e` of `X` such that `e` is
`C^n` on its source and `e.symm` is `C^n` on its target form a structure groupoid
`TauCeti.contMDiffGroupoid I n X` on `X`. It plays for a manifold the role that Mathlib's
`contDiffGroupoid` plays for a model space, with smoothness read through the charts of `X`.

Its use is to build manifolds in two stages. A space `M` charted over the manifold `X`, whose
transition maps are `C^n` local diffeomorphisms of `X`, is a `C^n` manifold modelled on `I` for
the composite charts `ChartedSpace.comp H X M`
(`TauCeti.isManifold_of_hasGroupoid_contMDiffGroupoid`). For instance, the total space of a fibre
bundle is charted over the product of its base and its fibre by its trivializations, and its smooth
atlas is obtained in this way when the fibre is itself a manifold.

## Main definitions

* `TauCeti.contMDiffPregroupoid I n X`: the maps of `X` that are `C^n` on a set.
* `TauCeti.contMDiffGroupoid I n X`: the open partial homeomorphisms of `X` that are `C^n` with
  `C^n` inverse.

## Main results

* `TauCeti.mem_contMDiffGroupoid_iff`: membership is smoothness of the map on its source and of its
  inverse on its target.
* `TauCeti.isManifold_of_hasGroupoid_contMDiffGroupoid`: a space charted over a `C^n` manifold `X`
  with transitions in `contMDiffGroupoid I n X` is a `C^n` manifold for the composite charts.
* `TauCeti.contDiffAt_of_mem_contDiffGroupoid`: a member of the `C^n` groupoid of the model space
  is `C^n` at each point of its source.
* `TauCeti.mem_contDiffGroupoid_iff_contDiffOn`: membership in the `C^n` groupoid of the model
  space is `C^n` smoothness of the map on its source and of its inverse on its target.
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]

section Groupoid

variable (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω) (X : Type*) [TopologicalSpace X]
  [ChartedSpace H X]

variable {I n X}

end Groupoid

variable {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X]

/-- A member of the `C^n` groupoid of the model space is `C^n` at every point of its source. -/
theorem contDiffAt_of_mem_contDiffGroupoid {f : OpenPartialHomeomorph E E}
    (hf : f ∈ contDiffGroupoid n 𝓘(𝕜, E)) {z : E} (hz : z ∈ f.source) : ContDiffAt 𝕜 n f z :=
  (contMDiffOn_of_mem_contDiffGroupoid hf).contDiffOn.contDiffAt (f.open_source.mem_nhds hz)

end TauCeti
