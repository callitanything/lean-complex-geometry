/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/ContMDiff/MFDeriv.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Regularity of differentials applied to sections and of derivatives in families

For a jointly `C^m` family of maps from a normed space to another normed space, the derivative
in the vector-space variable is jointly `C^n` when `n + 1 ≤ m`. The parameter may range over
a manifold. Iterating, the `i`-th derivative in the vector-space variable loses `i` orders of
joint regularity; the order `i` counts only derivatives in that variable. This supplies derivative
regularity for parameter-dependent coordinate formulas, including the Christoffel symbols of a
metric family and every finite jet of its coefficients.

The same holds for a jointly `C^m` family of maps `f q : M → N` between manifolds: the tangent
maps `T(f q) : TM → TN` form a jointly `C^n` map `Q × TM → TN`
(`ContMDiff.contMDiff_tangentMap_family`). This is how differentials of a smooth family of
diffeomorphisms act smoothly on tangent tensors, for instance in pulling back a family of almost
complex structures along a family of diffeomorphisms.

The differential of a vector-valued function is a section of the bundle of linear maps;
its regularity at a point also loses one derivative.

## Main results

* `ContMDiff.contMDiff_totalSpaceMk_mvfderiv`: the differential of a `C^(n+1)` function is a
  `C^n` section of the bundle of linear maps;
  `ContMDiffAt.contMDiffAt_totalSpaceMk_mvfderiv` is the pointwise statement.

* `ContMDiffAt.mfderiv_right`: the differentials of the members of a jointly `C^m` family of
  maps between manifolds, in tangent coordinates, are jointly `C^n` when `n + 1 ≤ m`.
* `ContMDiffAt.fderiv_right`: the derivative in the vector-space variable of a jointly `C^m`
  family is jointly `C^n` when `n + 1 ≤ m`.
* `ContMDiffAt.deriv_uncurry`: the partial derivative in a scalar parameter of a jointly `C^m`
  function is jointly `C^n` when `n + 1 ≤ m`.
* `TauCeti.continuous_deriv_slice_fst_of_contMDiffAt`: the partial derivative in a scalar
  parameter is continuous along any slice where the family is jointly `C¹`.
* `TauCeti.continuous_mul_deriv_slice_fst_of_zero_off`: a continuous weight supported on a
  closed set only needs joint regularity on that part of the slice.
* `ContMDiffAt.iteratedFDeriv_right`: the `i`-th iterated derivative in the vector-space variable
  of a jointly `C^n` family is jointly `C^m` when `m + i ≤ n`.
* `ContMDiff.contMDiff_tangentMap_family`: the tangent maps of a jointly `C^m` family of maps
  between manifolds form a jointly `C^n` map when `n + 1 ≤ m`.

Applying the differential of a `C^(n+1)` map to a `C^n` tangent section gives a `C^n`
tangent field along the map (`ContMDiffAt.mfderiv_apply_sectionAlong`).

## Formal sources

* Mathlib's `ContMDiffAt.mfderiv` and `ContDiffAt.iteratedFDeriv_right`.
* Mathlib's `ContMDiff.contMDiff_tangentMap` and `contMDiff_equivTangentBundleProd_symm`: the
  tangent map of a member of a family is that of the uncurried family on the vectors `(0, v)`.
-/

public section

open scoped ContDiff Manifold Topology

section SectionAlong

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  [TopologicalSpace HP] [TopologicalSpace P] [ChartedSpace HP P]
  {IP : ModelWithCorners 𝕜 EP HP} {b : P → M}
  {f : M → N} {s : ∀ y : P, TangentSpace I (b y)} {x : P} {m n : ℕ∞ω} {u : Set P}

/-- The differential of a map regular at a point sends a tangent section regular within a
set to a field along the map, losing one derivative of the map. No metric or
finite-dimensionality assumption is needed. -/
theorem ContMDiffWithinAt.mfderiv_apply_sectionAlong
    (hs : ContMDiffWithinAt IP (I.prod 𝓘(𝕜, E)) n
      (fun y ↦ Bundle.TotalSpace.mk' E (b y) (s y)) u x)
    (hf : ContMDiffAt I J m f (b x)) (hnm : n + 1 ≤ m) :
    ContMDiffWithinAt IP (J.prod 𝓘(𝕜, F)) n
      (fun y ↦ Bundle.TotalSpace.mk' F (f (b y)) (mfderiv I J f (b y) (s y))) u x := by
  -- The tangent map composed with a section is the bundled differential applied to that section.
  simpa only [Function.comp_def, tangentMap] using
    (hf.contMDiffAt_tangentMap hnm).comp_contMDiffWithinAt x hs

/-- The differential of a `C^m` map sends a `C^n` tangent section to a `C^n` field along
it when `n + 1 ≤ m`. No metric or finite-dimensionality assumption is needed. -/
theorem ContMDiffAt.mfderiv_apply_sectionAlong (hf : ContMDiffAt I J m f (b x))
    (hs : ContMDiffAt IP (I.prod 𝓘(𝕜, E)) n
      (fun y ↦ Bundle.TotalSpace.mk' E (b y) (s y)) x)
    (hnm : n + 1 ≤ m) :
    ContMDiffAt IP (J.prod 𝓘(𝕜, F)) n
      (fun y ↦ Bundle.TotalSpace.mk' F (f (b y)) (mfderiv I J f (b y) (s y))) x :=
  ContMDiffWithinAt.mfderiv_apply_sectionAlong hs hf hnm

end SectionAlong

section ModelSectionAlong

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F D : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {f : E → N} {b s : D → E} {x : D} {m n : ℕ∞ω}

end ModelSectionAlong

section Family

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  [TopologicalSpace HP] [TopologicalSpace P] [ChartedSpace HP P]
  {IP : ModelWithCorners 𝕜 EP HP} [IsManifold IP 1 P] {m n : ℕ∞ω}

end Family

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners 𝕜 G H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold J 1 P]
  {g : P → E → F} {m n : ℕ∞ω} {z : P × E}

namespace TauCeti

end TauCeti

section TangentMap

open Bundle

variable {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace 𝕜 EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners 𝕜 EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
  {HM M : Type*} [TopologicalSpace HM] {I : ModelWithCorners 𝕜 E HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I 1 M]
  {HN N : Type*} [TopologicalSpace HN] {I' : ModelWithCorners 𝕜 F HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold I' 1 N]

end TangentMap

section VectorValued

open Bundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

end VectorValued
