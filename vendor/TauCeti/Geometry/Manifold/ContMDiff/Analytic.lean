/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/ContMDiff/Analytic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import TauCeti.Geometry.Manifold.ContMDiff.Defs
public import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Analytic maps on manifolds, read in charts

On a manifold modelled without boundary, Mathlib's `C^ω` maps (`ContMDiffAt I I' ω f x`) are
exactly the maps whose coordinate expressions in charts are analytic in the sense of convergent
power series (`AnalyticAt`). This file records that dictionary, so that results about analytic
functions on open subsets of a normed space (identity theorem, semianalytic presentations,
complexification) can be applied to analytic functions on analytic manifolds chart by chart.

* The change of coordinates between two charts of the maximal `C^ω` atlas is analytic on its
  (open) domain.
* A map is `C^ω` at `x` if and only if it is continuous at `x` and its coordinate expression in
  any charts of the maximal atlases at `x` and `f x` is analytic at the coordinate of `x`; for a
  function with values in a normed space, continuity is automatic. Only the converse direction
  needs a complete target. On an open subset of a chart domain, being `C^ω` is analyticity of the
  coordinate expression on the image of that subset.
* The identity theorem: two functions that are `C^ω` on a preconnected set and agree near one of
  its points agree on all of it.

The model is assumed boundaryless throughout, so that chart images of open sets are open and
`C^ω` within the model's range is `C^ω` on a neighbourhood.

## Main results

* `ModelWithCorners.analyticOnNhd_extendCoordChange`,
  `ModelWithCorners.analyticAt_extendCoordChange`, `TauCeti.analyticOnNhd_ext_coord_change`,
  `OpenPartialHomeomorph.analyticOnNhd_extendTrans_symm_trans`, and
  `OpenPartialHomeomorph.analyticOnNhd_extendTrans_symm_trans_map`:
  changes of coordinates in a `C^ω` atlas, and the coordinate expression of a `C^ω` map in two
  charts, are analytic; the first is the special case of the second for the identity.
* `ContMDiffAt.analyticAt_extend_comp_extend_symm`, `ContMDiffAt.analyticAt_writtenInExtChartAt`,
  `TauCeti.contMDiffAt_omega_iff_of_mem_maximalAtlas` and `TauCeti.contMDiffAt_omega_iff`: `C^ω`
  maps between manifolds in arbitrary and in preferred charts.
* `ContMDiffAt.analyticAt_comp_extend_symm`,
  `TauCeti.contMDiffAt_omega_iff_analyticAt_of_mem_maximalAtlas` and
  `TauCeti.contMDiffAt_omega_iff_analyticAt`: `C^ω` functions with values in a normed space;
  `TauCeti.contMDiffAt_modelSpace_omega_iff_analyticAt` is the case of the trivial model.
* `TauCeti.contMDiffOn_omega_iff_analyticOnNhd_of_mem_maximalAtlas`: the same on open subsets of a
  chart domain.
* `TauCeti.eqOn_of_preconnected_of_eventuallyEq_of_contMDiffAt` and
  `ContMDiff.eq_of_eventuallyEq`: the identity theorem.
-/

public section

open Filter Function IsManifold Set Topology

open scoped ContDiff Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {e e' : OpenPartialHomeomorph M H} {x : M}

/-! ### Changes of coordinates -/

namespace ModelWithCorners

end ModelWithCorners

/-! ### `C^ω` maps in charts -/

/-- A function with values in a normed space that is `C^ω` at `x` has an analytic coordinate
expression at the coordinate of `x` in any chart at `x` of the maximal `C^ω` atlas. -/
theorem ContMDiffAt.analyticAt_comp_extend_symm {f : M → F}
    (hf : ContMDiffAt I 𝓘(𝕜, F) ω f x) (he : e ∈ maximalAtlas I ω M) (hx : x ∈ e.source) :
    AnalyticAt 𝕜 (f ∘ (e.extend I).symm) (I (e x)) :=
  ((TauCeti.contMDiffAt_iff_contDiffAt_comp_extend_symm he hx).1 hf).analyticAt

namespace TauCeti

/-- **Analytic functions in charts.** For a boundaryless model, a function with values in a
complete normed space is `C^ω` at `x` if and only if its coordinate expression in a chart `e` at `x`
of the maximal `C^ω` atlas is analytic at the coordinate of `x`. -/
theorem contMDiffAt_omega_iff_analyticAt_of_mem_maximalAtlas [CompleteSpace F] {f : M → F}
    (he : e ∈ maximalAtlas I ω M) (hx : x ∈ e.source) :
    ContMDiffAt I 𝓘(𝕜, F) ω f x ↔ AnalyticAt 𝕜 (f ∘ (e.extend I).symm) (e.extend I x) :=
  ⟨fun hf ↦ hf.analyticAt_comp_extend_symm he hx,
    fun hf ↦ (contMDiffAt_iff_contDiffAt_comp_extend_symm he hx).2 hf.contDiffAt⟩

/-! ### The identity theorem -/

end TauCeti

end
