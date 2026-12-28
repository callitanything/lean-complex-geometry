/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/LocalDiffeomorph/Composition.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace


/-!
# Cancelling local diffeomorphisms from compositions

A continuous map into a manifold is `C^n` exactly when its composite with a `C^n` local
diffeomorphism is `C^n`. This file provides pointwise-within, on-set, and global versions of this
cancellation principle.

Dually, a map out of a manifold is `C^m` at the image of a point at which `p` is a `C^n` local
diffeomorphism, for `m ≤ n`, exactly when its precomposite with `p` is `C^m` at that point. For a
surjective local diffeomorphism, such as the orbit projection of a free properly discontinuous
action, this characterises the `C^m` maps out of its target. The same holds for maps out of a
product `A × B` whose second factor is the target of `p`, precomposed with `Prod.map id p`; this
characterises the `C^m` maps `A × B → N`, such as flows on a quotient manifold. A map out of an
open subset `U` of the target is `C^m` at `p x ∈ U` when, at each `p y ∈ U`, it agrees with a map
that is `C^m` at `x`.

Precomposing a `C^n` local diffeomorphism out of a normed space `E` with a continuous linear
equivalence `E' ≃L[𝕜] E` gives again a `C^n` local diffeomorphism
(`IsLocalDiffeomorph.comp_continuousLinearEquiv`); for open embeddings this is Mathlib's
`Homeomorph.isOpenEmbedding_comp_iff`. For a linear isometry `R`, both facts are also stated for
`e ∘ R` itself (`Topology.IsOpenEmbedding.comp_linearIsometryEquiv`,
`IsLocalDiffeomorph.comp_linearIsometryEquiv`): the coercion of `R` to a continuous linear
equivalence is not reducibly equal to `R`, so instances built from the general statements would not
apply to `e ∘ R`.

## Main results

* `IsLocalDiffeomorphAt.comp_contMDiffWithinAt_iff`, `IsLocalDiffeomorphAt.comp_contMDiffAt_iff`:
  pointwise-within and pointwise cancellation.
* `IsLocalDiffeomorphOn.comp_contMDiffOn_iff`: on-set cancellation, for a map into a set on which
  `p` is a local diffeomorphism, and `IsLocalDiffeomorph.comp_contMDiffOn_iff` when `p` is one
  everywhere.
* `IsLocalDiffeomorph.comp_contMDiff_iff`: global cancellation.
* `IsLocalDiffeomorphAt.contMDiffAt_comp_iff`: pointwise cancellation on the source side.
* `IsLocalDiffeomorphAt.mdifferentiableAt_comp_iff`, `IsLocalDiffeomorphAt.mfderiv_comp`,
  `IsLocalDiffeomorphAt.mvfderiv_comp`, `IsLocalDiffeomorphAt.range_mfderiv_comp`,
  `IsLocalDiffeomorphAt.range_mvfderiv_comp`, `IsLocalDiffeomorphAt.injective_mfderiv_comp_iff`,
  `IsLocalDiffeomorphAt.isInvertible_mfderiv_comp_iff`: differentiability, chain rule, range,
  injectivity, and invertibility of the manifold derivative under precomposition with a local
  diffeomorphism.
* `IsLocalDiffeomorphAt.ker_mfderiv_comp`: postcomposing with a local diffeomorphism does not
  change the kernel of the differential.
* `IsLocalDiffeomorphAt.contMDiffAt_of_forall_eq`: a sufficient condition for `C^m` maps out of
  an open subset of the target.
* `IsLocalDiffeomorph.contMDiff_comp_iff`: global cancellation on the source side, for a
  surjective local diffeomorphism.
* `IsLocalDiffeomorph.existsUnique_contMDiff_comp_eq`: a `C^m` map constant on the fibres of a
  surjective local diffeomorphism descends to a unique `C^m` map on its target.
* `IsLocalDiffeomorphAt.contMDiffAt_comp_prodMap_iff`,
  `IsLocalDiffeomorph.contMDiff_comp_prodMap_iff`: the same cancellation for maps out of a
  product, along the second factor.
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {I' : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {p : M → B} {f : N → M}

/-- If `p` is a `C^n` local diffeomorphism at `x` with `n ≠ 0`, a map `g` is differentiable at
`p x` exactly when `g ∘ p` is differentiable at `x`. -/
theorem _root_.IsLocalDiffeomorphAt.mdifferentiableAt_comp_iff {x : M} {g : B → N}
    (hp : IsLocalDiffeomorphAt I J n p x) (hn : n ≠ 0) :
    MDifferentiableAt I I' (g ∘ p) x ↔ MDifferentiableAt J I' g (p x) := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.comp x (hp.mdifferentiableAt hn)⟩
  -- near `p x`, the map `g` agrees with `(g ∘ p) ∘ q` for the local inverse `q` of `p`
  have hcomp : MDifferentiableAt J I' ((g ∘ p) ∘ hp.localInverse) (p x) :=
    hg.comp_of_eq (p x) (hp.mdifferentiableAt_localInverse hn)
      (hp.localInverse_left_inv hp.localInverse_mem_target)
  exact hcomp.congr_of_eventuallyEq (hp.localInverse_eventuallyEq_right.fun_comp g).symm

section Prod

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

end Prod

section ContinuousLinearEquiv

end ContinuousLinearEquiv

end TauCeti
