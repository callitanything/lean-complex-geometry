/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/LocalDiffeomorph/Injective.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Topology.IsLocalHomeomorph.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Topology.PartitionOfUnity.Basic

/-!
# Injective local diffeomorphisms on open sets

A local diffeomorphism that is injective on an open set identifies that set smoothly with
its image. The inverse is smooth because it agrees near each image point with a local
smooth inverse.

Main results:
* `IsLocalDiffeomorphOn.contMDiffOn_invFunOn`: the inverse on an injective open set is smooth.
* `IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn`: the partial diffeomorphism onto the image,
  with simp lemmas for its source, target, forward function and inverse.
* `IsLocalDiffeomorph.diffeomorphOfInjective`: an injective local diffeomorphism as a
  diffeomorphism onto its open image.
* `IsLocalDiffeomorphOn.exists_image_setOf_le_eq`: the image of a compact sublevel contained in
  the open set is again a sublevel, of a continuous function agreeing with the original one read
  through the inverse near the image of the level.
* `IsLocalDiffeomorph.diffeomorphOfInjectiveOfRangeEq`: the same construction onto a
  specified open range, with forward and inverse computation laws.

The construction extends Mathlib's `IsLocalDiffeomorph.diffeomorphOfBijective`, using
`Set.InjOn.toPartialEquiv` for the inverse and its inverse laws. Nonemptiness of the domain
is required to define the inverse function outside the image, even when the open set is empty.

Reference: J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Proposition 4.6.
-/

public section

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞} {f : M → N} {s : Set M}

namespace IsLocalDiffeomorphOn

variable [Nonempty M]

/-- The inverse of a local diffeomorphism injective on an open set is `C^n` on its image.
The values chosen outside the image impose no regularity requirement. -/
theorem contMDiffOn_invFunOn (hf : IsLocalDiffeomorphOn I J n f s)
    (hs : IsOpen s) (hinj : InjOn f s) :
    ContMDiffOn J I n (invFunOn f s) (f '' s) := by
  rintro _ ⟨x, hx, rfl⟩
  let h := hf ⟨x, hx⟩
  have hmem : s ∈ 𝓝 (h.localInverse (f x)) := by
    rw [h.localInverse_left_inv h.localInverse_mem_target]
    exact hs.mem_nhds hx
  refine (h.contMDiffAt_localInverse.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h.continuousAt_localInverse.eventually_mem hmem,
    h.localInverse_open_source.mem_nhds h.localInverse_mem_source] with y hys hy
  rw [← hinj.leftInvOn_invFunOn hys, h.localInverse_right_inv hy]

/-- A local diffeomorphism injective on an open set, packaged as a partial diffeomorphism
with that source and its actual image as target. No global injectivity is needed. -/
def partialDiffeomorphOfInjOn (hf : IsLocalDiffeomorphOn I J n f s)
    (hs : IsOpen s) (hinj : InjOn f s) : PartialDiffeomorph I J M N n where
  toPartialEquiv := hinj.toPartialEquiv f s
  open_source := hs
  open_target := hf.isLocalHomeomorphOn.isOpen_image hs
  contMDiffOn_toFun := hf.contMDiffOn
  contMDiffOn_invFun := hf.contMDiffOn_invFunOn hs hinj

/-- The assembled partial diffeomorphism has exactly the prescribed open source. -/
@[simp] theorem partialDiffeomorphOfInjOn_source (hf : IsLocalDiffeomorphOn I J n f s)
    (hs : IsOpen s) (hinj : InjOn f s) :
    (hf.partialDiffeomorphOfInjOn hs hinj).source = s := (rfl)

/-- The target of the assembled partial diffeomorphism is the image of its source. -/
@[simp] theorem partialDiffeomorphOfInjOn_target (hf : IsLocalDiffeomorphOn I J n f s)
    (hs : IsOpen s) (hinj : InjOn f s) :
    (hf.partialDiffeomorphOfInjOn hs hinj).target = f '' s := (rfl)

/-- The assembled partial diffeomorphism retains the original forward function everywhere. -/
@[simp] theorem coe_partialDiffeomorphOfInjOn (hf : IsLocalDiffeomorphOn I J n f s)
    (hs : IsOpen s) (hinj : InjOn f s) :
    ⇑(hf.partialDiffeomorphOfInjOn hs hinj) = f := (rfl)

end IsLocalDiffeomorphOn

section Sublevel

variable {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [Nonempty M]
  [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  {n : WithTop ℕ∞} {f : M → N} {s : Set M}

end Sublevel

namespace IsLocalDiffeomorph

variable (hf : IsLocalDiffeomorph I J n f) (hinj : Injective f)

end IsLocalDiffeomorph
