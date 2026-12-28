/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/SmoothEmbedding/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Geometry.Manifold.Immersion.Basic

/-!
# Bundled smooth embeddings

Mathlib provides the predicate `Manifold.IsSmoothEmbedding I J n f`, saying that a map between
manifolds is a `C^n` immersion and a topological embedding, but it does not bundle maps satisfying
that predicate. This file adds that small bundled type, in which geometric knot and link
presentations are phrased: a smooth presentation is a smooth embedding of the circle into an
ambient manifold, and it is handled as data rather than as a bare function plus detached
hypotheses.

The file deliberately stays at the general manifold level. Smooth knot presentations, embeddings
of the circle, are special cases of this type, while the same bundled smooth embeddings are also
the inputs of the tubular-neighbourhood and surgery constructions.

## Main definitions

* `TauCeti.SmoothEmbedding I J n M N`: bundled `C^n` smooth embeddings `M → N`.
* `TauCeti.SmoothEmbedding.toContinuousMap`: the underlying continuous map, implemented through
  Mathlib's generic `ContinuousMapClass` coercion.
* `TauCeti.SmoothEmbedding.ofIsSmoothEmbedding`: bundle a map satisfying Mathlib's
  `Manifold.IsSmoothEmbedding` predicate.
* `TauCeti.SmoothEmbedding.id`: the identity smooth embedding.
* `TauCeti.SmoothEmbedding.ofOpens`: the inclusion of an open subset as a smooth embedding.
* `TauCeti.SmoothEmbedding.prodMap`: the product of two bundled smooth embeddings.
* `TauCeti.SmoothEmbedding.sumInl` / `sumInr`: the coproduct inclusions as smooth embeddings.

## Main results

* `Manifold.IsSmoothEmbedding.contMDiffWithinAt_iff_comp`,
  `Manifold.IsSmoothEmbedding.contMDiffAt_iff_comp`,
  `Manifold.IsSmoothEmbedding.contMDiffOn_iff_comp`,
  `Manifold.IsSmoothEmbedding.contMDiff_iff_comp`: smoothness (within a set, at a point, on a set,
  or globally) can be tested after composition with a smooth embedding, without a separate
  continuity hypothesis.
* `TauCeti.isSmoothEmbedding_prodMkLeft_of_extChartAt_eq_zero`: the slice `x ↦ (x, c)` of a product
  `M × M'` is a smooth embedding when the preferred chart of `M'` at `c` sends `c` to `0`.
* `Manifold.IsImmersion.isSmoothEmbedding_of_isProperMap`: an injective proper immersion is a
  smooth embedding.
* `Manifold.IsSmoothEmbedding.of_le`: lowering the regularity order preserves smooth embeddings.
* `Topology.IsEmbedding.isSmoothEmbedding_of_writtenInExtChartAt_eqOn`: a complemented linear
  normal form in preferred charts makes an embedding a smooth embedding, including corners.
* `ContinuousLinearMap.HasLeftInverse.isSmoothEmbedding`,
  `ContinuousLinearMap.isSmoothEmbedding_of_injective`: a continuous linear map with a continuous
  linear left inverse, for instance an injective one into a finite-dimensional space over a
  complete field, is a `C^n` embedding.
* `Manifold.IsSmoothEmbedding.tangentMap_injective`,
  `TauCeti.SmoothEmbedding.tangentMap_injective`: injectivity of `tangentMap` for positive-order
  smooth embeddings.

The construction is a thin wrapper around Mathlib's
`Manifold.IsSmoothEmbedding` API, especially `IsSmoothEmbedding.id`, `of_opens`, `prodMap`,
`sumInl`, and `sumInr`.
-/

public section

open scoped Manifold ContDiff
open Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {G : Type*} [TopologicalSpace G] {G' : Type*} [TopologicalSpace G']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'}
  {I' : ModelWithCorners 𝕜 F G} {J' : ModelWithCorners 𝕜 F' G'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace G M']
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']
  {n : ℕ∞ω}

namespace Manifold.IsSmoothEmbedding

end Manifold.IsSmoothEmbedding

namespace TauCeti

/-- A bundled `C^n` smooth embedding between manifolds.

This is a bundled `ContMDiffMap` whose underlying function satisfies Mathlib's
`Manifold.IsSmoothEmbedding`: it is both a `C^n` immersion and a topological embedding. -/
structure SmoothEmbedding (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 E' H')
    (n : ℕ∞ω) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (N : Type*) [TopologicalSpace N] [ChartedSpace H' N] where
  /-- The underlying bundled smooth map. -/
  toContMDiffMap : C^n⟮I, M; J, N⟯
  /-- The underlying map is a smooth embedding in Mathlib's predicate sense. -/
  isSmoothEmbedding_toFun : Manifold.IsSmoothEmbedding I J n (toContMDiffMap : M → N)

namespace SmoothEmbedding

variable {f g : SmoothEmbedding I J n M N}

instance instFunLike : FunLike (SmoothEmbedding I J n M N) M N where
  coe f := f.toContMDiffMap
  coe_injective f g h := by
    cases f
    cases g
    have hfg := ContMDiffMap.coe_injective h
    cases hfg
    rfl

instance instContinuousMapClass : ContinuousMapClass (SmoothEmbedding I J n M N) M N where
  map_continuous f := f.toContMDiffMap.contMDiff.continuous

/-- A bundled smooth embedding is a `C^n` map. -/
theorem contMDiff (f : SmoothEmbedding I J n M N) : ContMDiff I J n f :=
  f.toContMDiffMap.contMDiff

/-- A bundled smooth embedding satisfies Mathlib's smooth-embedding predicate. -/
theorem isSmoothEmbedding (f : SmoothEmbedding I J n M N) :
    Manifold.IsSmoothEmbedding I J n f :=
  f.isSmoothEmbedding_toFun

/-- A bundled smooth embedding is an immersion. -/
theorem isImmersion (f : SmoothEmbedding I J n M N) : Manifold.IsImmersion I J n f :=
  f.isSmoothEmbedding.isImmersion

/-- A bundled smooth embedding is a topological embedding. -/
theorem isEmbedding (f : SmoothEmbedding I J n M N) : IsEmbedding f :=
  f.isSmoothEmbedding.isEmbedding

/-- Bundle a map satisfying Mathlib's smooth-embedding predicate as a smooth embedding. -/
def ofIsSmoothEmbedding (f : M → N) (hf : Manifold.IsSmoothEmbedding I J n f) :
    SmoothEmbedding I J n M N where
  toContMDiffMap := ⟨f, hf.contMDiff⟩
  isSmoothEmbedding_toFun := hf

@[simp]
theorem ofIsSmoothEmbedding_apply (f : M → N) (hf : Manifold.IsSmoothEmbedding I J n f) (x : M) :
    ofIsSmoothEmbedding (I := I) (J := J) (n := n) f hf x = f x := by
  rw [ofIsSmoothEmbedding.eq_def]
  rfl

end SmoothEmbedding

end TauCeti
