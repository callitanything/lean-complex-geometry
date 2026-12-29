/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/ContMDiff/Atlas.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Charts of the model vector space read through a preferred chart

On a manifold with a boundaryless model `I`, the extended chart at a point identifies a
neighbourhood of that point with an open subset of the model vector space `E`. A chart `c` of the
`C^n` maximal atlas of `E` itself can therefore be read through it: the composite
`I.symm ∘ c ∘ extChartAt I x` is a chart of the manifold, and it lies in the `C^n` maximal atlas.
This carries normal forms found in the model vector space, such as those produced by an inverse
function theorem in coordinates, back to the manifold.

A chart `φ` of the maximal atlas of a manifold modelled on `E`, times the identity of a normed
space `F`, is smooth on its source as a map `M × F → E × F`, and so is its inverse on its target;
here `E × F` carries the model `𝓘(𝕜, E × F)` of the vector space rather than the product model.

Similarly, a maximal-atlas chart `c` transported to another normed space `F` by a homeomorphism
`Ψ : E ≃ₜ F` via `OpenPartialHomeomorph.extendTrans` is `C^n` on its source when `Ψ` is `C^n` on
the target of `c.extend I`, and its inverse is `C^n` on the target of `c.extendTrans I Ψ` when
`Ψ.symm` is `C^n` on that target.

## Main results

* `TauCeti.conj_mem_maximalAtlas`, `TauCeti.conj_chartAt_mem_maximalAtlas`: a chart of the model
  vector space, read through a chart of the manifold's maximal atlas (or the preferred chart at a
  point), is a chart of the manifold's maximal atlas.
* `TauCeti.contMDiffAt_prodMap_id_of_mem_maximalAtlas`,
  `TauCeti.contMDiffAt_prodMap_symm_id_of_mem_maximalAtlas`: a chart times the identity, and its
  inverse, are smooth.
* `ContMDiffOn.contDiffOn_comp_symm_of_mem_maximalAtlas`,
  `ContMDiffAt.contDiffAt_comp_symm_of_mem_maximalAtlas`: a `C^n` map into a normed space, read
  through the inverse of a chart of the maximal atlas, is `C^n`.
* `OpenPartialHomeomorph.toDiffeomorphSourceTarget`: a maximal-atlas chart as a native C^n
  diffeomorphism between its intrinsic open source and target, including models with corners.
* `TauCeti.extChartAtDiffeomorph`: on a boundaryless model, the extended chart at a point as a
  native `C^n` diffeomorphism from `TauCeti.chartSourceOpens` onto `TauCeti.extChartTargetOpens`,
  the open target of the chart in the model vector space.
* `TauCeti.extChartAtRestrictDiffeomorph`: the extended chart at a point, restricted to the
  preimage of an open subset `C` of its target, as a native `C^n` diffeomorphism onto `C`; no
  boundarylessness is needed.
* `OpenPartialHomeomorph.contMDiffOn_extendTrans`, `OpenPartialHomeomorph.contMDiffAt_extendTrans`
  and `OpenPartialHomeomorph.contMDiffOn_extendTrans_symm`,
  `OpenPartialHomeomorph.contMDiffAt_extendTrans_symm`: `C^n` regularity of a maximal-atlas chart
  transported by `OpenPartialHomeomorph.extendTrans` and of its inverse.
* `OpenPartialHomeomorph.contDiffOn_comp_symm_of_contMDiffOn`: the transition map between two
  charts with values in a normed space that are `C^n` with `C^n` inverses is `C^n`.
* `OpenPartialHomeomorph.contMDiffAt_extend_symm`: the inverse of an extended chart `e.extend I`
  of the maximal atlas is `C^n` at every point of the interior of its target.
* `ContMDiffAt.contDiffAt_comp_prodMap_extend_symm`: a `C^n` family of maps on `P × M`, depending
  on a parameter in a normed space `P`, read in a chart of the maximal atlas, is `C^n`.
* `OpenPartialHomeomorph.exists_mem_maximalAtlas_source_subset`: any open neighbourhood `U` of a
  point `x` contains the source of a chart of the maximal atlas at `x`, the preferred chart at `x`
  restricted to `U`; translating it gives a chart of the maximal atlas centred at `x`, with
  `e x = 0` (`OpenPartialHomeomorph.exists_mem_maximalAtlas_apply_eq_zero`).
* `ContMDiffAt.contDiffAt_extChartAt_comp`: a `C^n` map from a normed space into a manifold is
  `C^n` when read in an extended chart whose source contains its value.
* `Homeomorph.contMDiffOn_liftCodTransition` and `Homeomorph.liftCodTransition_mem_maximalAtlas`:
  `Homeomorph.liftCodTransition` preserves `C^n` regularity and maximal-atlas membership when
  `L` and `L.symm` are `C^n` on the relevant sets.
-/

public section

open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- A chart of the model vector space, read through any chart `c₀` of the maximal atlas of a
manifold with a boundaryless model, is a chart of the manifold's maximal atlas. -/
theorem conj_mem_maximalAtlas [I.Boundaryless] [IsManifold I n M]
    {c₀ : OpenPartialHomeomorph M H} (hc₀ : c₀ ∈ IsManifold.maximalAtlas I n M)
    {c : OpenPartialHomeomorph E E} (hc : c ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n E) :
    ((c₀.transHomeomorph I.toHomeomorph).trans c).transHomeomorph
      I.toHomeomorph.symm ∈ IsManifold.maximalAtlas I n M := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · have h1 : ContMDiffOn I 𝓘(𝕜, E) n (I ∘ c₀)
        (((c₀.transHomeomorph I.toHomeomorph).trans c).transHomeomorph
          I.toHomeomorph.symm).source :=
      (I.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hc₀)).mono fun y hy => by
        simp only [mfld_simps] at hy
        exact hy.1
    have h2 := (contMDiffOn_of_mem_maximalAtlas hc).comp h1 fun y hy => by
      simp only [mfld_simps] at hy
      exact hy.2
    refine (I.contMDiffOn_symm.comp h2 fun y _ => by simp [I.range_eq_univ]).congr ?_
    intro y _
    simp [mfld_simps, ModelWithCorners.toHomeomorph_apply, ModelWithCorners.toHomeomorph_symm_apply]
  · have hmem : ∀ y ∈ (((c₀.transHomeomorph I.toHomeomorph).trans c).transHomeomorph
        I.toHomeomorph.symm).target,
        I y ∈ c.target ∧ I.symm (c.symm (I y)) ∈ c₀.target := fun y hy => by
      simpa [ModelWithCorners.toHomeomorph_apply, ModelWithCorners.toHomeomorph_symm_apply] using hy
    have h1 := (contMDiffOn_symm_of_mem_maximalAtlas hc).comp I.contMDiff.contMDiffOn
      fun y hy => (hmem y hy).1
    have h2 := I.contMDiffOn_symm.comp h1 fun y _ => by simp [I.range_eq_univ]
    refine ((contMDiffOn_symm_of_mem_maximalAtlas hc₀).comp h2 fun y hy =>
      (hmem y hy).2).congr ?_
    intro y _
    simp [mfld_simps, ModelWithCorners.toHomeomorph_apply, ModelWithCorners.toHomeomorph_symm_apply]

/-- A chart of the model vector space, read through the preferred chart at `x` of a manifold with
a boundaryless model, is a chart of the manifold's maximal atlas. -/
theorem conj_chartAt_mem_maximalAtlas [I.Boundaryless] [IsManifold I n M] (x : M)
    {c : OpenPartialHomeomorph E E} (hc : c ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n E) :
    (((chartAt H x).transHomeomorph I.toHomeomorph).trans c).transHomeomorph
      I.toHomeomorph.symm ∈ IsManifold.maximalAtlas I n M :=
  conj_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hc

section ProdMap

variable {F M' : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace M']
  [ChartedSpace E M'] {φ : OpenPartialHomeomorph M' E}

end ProdMap

section CompSymm

variable {F M' : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace M']
  [ChartedSpace E M'] {φ : OpenPartialHomeomorph M' E}

end CompSymm

end TauCeti

namespace Homeomorph

section LiftCodTransitionSmooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E'' F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

end LiftCodTransitionSmooth

end Homeomorph

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] {e : OpenPartialHomeomorph M H}

end OpenPartialHomeomorph

section Family

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  {P F : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {n : ℕ∞ω} {e : OpenPartialHomeomorph M H} {f : P × M → F} {p : P} {x : M}

end Family

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

end OpenPartialHomeomorph

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω}

end OpenPartialHomeomorph

namespace OpenPartialHomeomorph

/-- A chart of the maximal atlas at `x` whose source lies in a given open neighbourhood `U` of `x`:
the preferred chart at `x`, restricted to `U`. -/
theorem exists_mem_maximalAtlas_source_subset {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ∞ω} [IsManifold I n M] {x : M} {U : Set M} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ c : OpenPartialHomeomorph M H,
      c ∈ IsManifold.maximalAtlas I n M ∧ x ∈ c.source ∧ c.source ⊆ U := by
  refine ⟨_, restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) hU, ?_⟩
  rw [restr_source' _ _ hU]
  exact ⟨⟨mem_chart_source H x, hx⟩, fun _ hy ↦ hy.2⟩

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : ℕ∞ω}
  [IsManifold 𝓘(𝕜, E) n M]

end OpenPartialHomeomorph

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

end OpenPartialHomeomorph

namespace TauCeti

open TopologicalSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

open Set Filter
open scoped Topology

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

end TauCeti
