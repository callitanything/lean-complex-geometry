/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/ContMDiff/Subtype.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Logic.Function.Extend
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Ray

/-!
# Smoothness of maps into an open submanifold

A map into an open submanifold `U ⊆ M` is `C^n` exactly when its composition with the inclusion
`U → M` is `C^n`: the charts of `U` are restrictions of the charts of `M`, so smoothness is
insensitive to whether the codomain is read in the submanifold or in the ambient manifold.

Mathlib records this through `ContMDiffWithinAt.subtypeVal_comp_iff` within a set and through
`ContMDiffAt.subtypeVal_comp_iff` at a point, both at regularity `∞`. Since smoothness into a
manifold is a local invariant property at *every* regularity, the same characterizations hold for
arbitrary `n`; this file supplies them. In a convex open subset of a normed real space, these
characterizations show that the clamped affine segment is `C^n` on `[0, 1]` at every regularity.
In the other direction, a map out of an open submanifold that is `C^n` at a point stays `C^n`
there after extension to the whole manifold, as for Mathlib's `ContMDiff.extend_one`. For the same
reason a chart of the maximal atlas of `U`, extended along the inclusion, is a chart of the maximal
atlas of `M`, so data given in every chart of `M`, such as a density, can be read in the charts of
`U`.

## Main results

* `TauCeti.ContMDiffWithinAt.subtypeVal_comp_iff`, `TauCeti.ContMDiffAt.subtypeVal_comp_iff`,
  `TauCeti.ContMDiffOn.subtypeVal_comp_iff`, and `TauCeti.ContMDiff.subtypeVal_comp_iff`: a map
  into an open submanifold is `C^n` (within a set, at a point, on a set, globally) iff its
  composition with the inclusion is.
* `ContMDiff.restrictPreimage`: the restriction `f⁻¹(U) → U` of a `C^n` map to the preimage
  of an open subset is `C^n`.
* `ContMDiffAt.extend_subtypeVal`, `TauCeti.contMDiffAt_extend_subtypeVal_iff`,
  `ContDiffOn.contMDiff_comp_subtypeVal`, and `ContMDiff.exists_contDiffOn_extend`: an extension
  to `M` of a map on an open submanifold is `C^n` at a point of the submanifold exactly when the
  map is, a `ContDiffOn` map on an open subset of a normed space restricts to a `ContMDiff` map
  on the submanifold, and conversely a `ContMDiff` map on an open subset of a normed space has
  an ambient representative `ContDiffOn` on that subset.
* `ContMDiff.extend_one_of_mulTSupport_subset`, `ContMDiff.extend_zero_of_tsupport_subset`,
  `ContMDiff.extend_prodMap_subtypeVal_one`, and `ContMDiff.extend_prodMap_subtypeVal_zero`: global
  `C^n` extension by `1` (or `0`) of a `C^n` map on an open submanifold whose topological support
  lies in the submanifold, and of a `C^n` family `U × N → M'` trivial outside a closed subset of
  `U` in the first factor.
* `OpenPartialHomeomorph.liftOpenEmbedding_mem_maximalAtlas`: a chart of the maximal `C^n` atlas
  of an open submanifold `U ⊆ M`, extended along the inclusion, lies in the maximal `C^n` atlas of
  `M`.
* `TopologicalSpace.Opens.contMDiffAt_retraction`: the retraction of `M` onto an open subset `U`,
  the identity on `U` and constant off `U`, is `C^n` near every point of `U`.
* `TopologicalSpace.Opens.contMDiffOn_convexSegment`: the affine segment in a convex open subset
  of a normed real space is smooth on `[0, 1]` at every regularity.

## References

* Used to lift ambient curves (e.g. straight segments) to `C¹` curves in open submanifolds;
  see `TauCeti.Geometry.Manifold.Riemannian.Convex`.
-/

public section

open ChartedSpace Manifold Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {n : ℕ∞ω}

/-- A map into an open submanifold is `C^n` within a set at a point iff its composition with the
inclusion is, at every regularity: smoothness is a local invariant property and the charts agree. -/
@[simp]
theorem ContMDiffWithinAt.subtypeVal_comp_iff (U : Opens M') (f : M → U) (s : Set M)
    (x : M) :
    ContMDiffWithinAt I I' n (Subtype.val ∘ f) s x ↔ ContMDiffWithinAt I I' n f s x :=
  liftPropWithinAt_subtypeVal_comp_iff ..

/-- A map into an open submanifold is `C^n` on a set iff its composition with the inclusion is,
at every regularity. -/
@[simp]
theorem ContMDiffOn.subtypeVal_comp_iff (U : Opens M') (f : M → U) (s : Set M) :
    ContMDiffOn I I' n (Subtype.val ∘ f) s ↔ ContMDiffOn I I' n f s :=
  ⟨fun h a ha => (ContMDiffWithinAt.subtypeVal_comp_iff U f s a).mp (h a ha),
   fun h a ha => (ContMDiffWithinAt.subtypeVal_comp_iff U f s a).mpr (h a ha)⟩

/-- A map into an open submanifold is `C^n` iff its composition with the inclusion is, at every
regularity. -/
@[simp]
theorem ContMDiff.subtypeVal_comp_iff (U : Opens M') (f : M → U) :
    ContMDiff I I' n (Subtype.val ∘ f) ↔ ContMDiff I I' n f :=
  ⟨fun h _ => (ContMDiffWithinAt.subtypeVal_comp_iff U f Set.univ _).mp (h _),
   fun h _ => (ContMDiffWithinAt.subtypeVal_comp_iff U f Set.univ _).mpr (h _)⟩

end TauCeti

section Extend

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {n : ℕ∞ω}

/-- **Extending a map from an open submanifold.** If `g : U → M'` is `C^n` at a point `x` of the
open set `U`, then any extension of `g` to all of `M`, for instance by zero, is `C^n` at `x`: it
agrees with `g` on the neighbourhood `U` of `x`. -/
theorem ContMDiffAt.extend_subtypeVal {U : Opens M} {g : U → M'} {x : U}
    (hg : ContMDiffAt I I' n g x) (e : M → M') :
    ContMDiffAt I I' n (Subtype.val.extend g e) x := by
  rw [← contMDiffAt_subtype_iff]
  refine hg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
  exact Subtype.val_injective.extend_apply g e z

/-- A map on an open submanifold `U` is `C^n` at a point of `U` exactly when any of its extensions
to all of `M` is. -/
theorem TauCeti.contMDiffAt_extend_subtypeVal_iff {U : Opens M} {g : U → M'} {x : U} (e : M → M') :
    ContMDiffAt I I' n (Subtype.val.extend g e) x ↔ ContMDiffAt I I' n g x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.extend_subtypeVal e⟩
  rw [← contMDiffAt_subtype_iff] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
    (Subtype.val_injective.extend_apply g e z).symm)

end Extend

section Chart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] [Nonempty H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

end Chart

namespace TopologicalSpace.Opens

section Retraction

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

end Retraction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (U : Opens F) {n : ℕ∞ω}

end TopologicalSpace.Opens
