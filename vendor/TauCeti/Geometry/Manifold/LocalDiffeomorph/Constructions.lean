/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/LocalDiffeomorph/Constructions.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Geometry.Manifold.ContMDiff.Prod
-- Access the body of `IsLocalDiffeomorphAt` to lower the regularity of its witness.
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Constructions of partial diffeomorphisms

Basic ways of producing a `PartialDiffeomorph` include lowering the regularity of a given one and
reading a continuous linear equivalence as one at any regularity. Mathlib's
`ContinuousLinearEquiv.toDiffeomorph` gives the latter at regularity `∞` only, so it does not cover
the analytic regularity `ω`. An open partial homeomorphism between manifolds which is `C^n` in
both directions is a `C^n` partial diffeomorphism, so it and its inverse are `C^n` local
diffeomorphisms on its source and its target. A transition between charts taking specified points
to the same coordinate gives a local change of parameters intertwining those charts. The file also
records that the coordinate axes of a partial diffeomorphism into a real Euclidean space, centred
at a point, pull back to curves through that point.

It also provides extensionality for `PartialDiffeomorph` via its underlying `PartialEquiv`, and
records the source, target, forward map and inverse map of Mathlib's composition
`PartialDiffeomorph.trans`, so that callers need not unfold it through `OpenPartialHomeomorph`.

## Main definitions

* `PartialDiffeomorph.ofLE`: a `C^n` partial diffeomorphism as a `C^m` one, for `m ≤ n`.
* `OpenPartialHomeomorph.toPartialDiffeomorphOfContMDiffOn`: an open partial homeomorphism between
  manifolds which is `C^n` in both directions, as a partial diffeomorphism. The model-space case is
  `TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph`.
* `ContinuousLinearEquiv.toPartialDiffeomorph`: a continuous linear equivalence as a `C^n` partial
  diffeomorphism defined everywhere, for any `n`.
* `ContinuousLinearEquiv.toPartialDiffeomorphProd`: a continuous linear equivalence onto a product
  `F × G` as a `C^n` partial diffeomorphism onto the product manifold, modelled on
  `𝓘(𝕜, F).prod 𝓘(𝕜, G)`.
* `PartialDiffeomorph.trans_source`, `PartialDiffeomorph.trans_target`,
  `PartialDiffeomorph.coe_trans`, `PartialDiffeomorph.coe_trans_symm`: the composition of partial
  diffeomorphisms, computed componentwise.

## Main results

* `OpenPartialHomeomorph.isLocalDiffeomorphAt_of_contMDiffOn`,
  `OpenPartialHomeomorph.isLocalDiffeomorphAt_symm_of_contMDiffOn`: an open partial homeomorphism
  which is `C^n` in both directions, and its inverse, are `C^n` local diffeomorphisms on its source
  and on its target.
* `PartialDiffeomorph.contDiffOn_comp_of_contMDiffOn`: the coordinate map `Φ ∘ u` of a `Cᵏ` map
  `u` from a normed space into the source of a `Cⁿ` partial diffeomorphism `Φ` into a normed
  space is `Cᵏ`, for `k ≤ n`.
* `PartialDiffeomorph.toPartialEquiv_injective` and `PartialDiffeomorph.ext`: extensionality for
  `PartialDiffeomorph` through its underlying `PartialEquiv`.
* `PartialDiffeomorph.coe_toPartialEquiv_symm`: the inverse of the underlying `PartialEquiv` is
  the inverse of the partial diffeomorphism.
* `PartialDiffeomorph.exists_transition`: charts with a common coordinate induce a local change
  of parameters carrying the specified points to one another.
* `ContinuousLinearEquiv.hasMFDerivAt_toPartialDiffeomorphProd`: for `A : E ≃L[𝕜] F × G`, the
  partial diffeomorphism `A.toPartialDiffeomorphProd` has derivative `A` at every point.
* `PartialDiffeomorph.exists_curve_single_axis`: pulling a coordinate axis back through a
  partial diffeomorphism into `EuclideanSpace ℝ ι` gives a curve through the centre point, `C^n`
  near `0`.
-/

public section

noncomputable section

open Filter Topology
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {m n : WithTop ℕ∞}

namespace PartialDiffeomorph

section ContDiffOn

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

end ContDiffOn

section Trans

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 F' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  (Φ : PartialDiffeomorph I J M N n) (Ψ : PartialDiffeomorph J K N P n)

end Trans

open Set

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 G H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

section Axis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

end Axis

end PartialDiffeomorph

namespace ContinuousLinearEquiv

section Prod

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

end Prod

end ContinuousLinearEquiv

namespace OpenPartialHomeomorph

variable (Θ : OpenPartialHomeomorph M N)

/-- An open partial homeomorphism between manifolds which is `C^n` on its source, with `C^n`
inverse on its target, is a `C^n` partial diffeomorphism. -/
def toPartialDiffeomorphOfContMDiffOn (hΘ : ContMDiffOn I J n Θ Θ.source)
    (hΘsymm : ContMDiffOn J I n Θ.symm Θ.target) : PartialDiffeomorph I J M N n where
  toPartialEquiv := Θ.toPartialEquiv
  open_source := Θ.open_source
  open_target := Θ.open_target
  contMDiffOn_toFun := hΘ
  contMDiffOn_invFun := hΘsymm

/-- An open partial homeomorphism which is `C^n` in both directions is a `C^n` local
diffeomorphism at every point of its source. -/
theorem isLocalDiffeomorphAt_of_contMDiffOn (hΘ : ContMDiffOn I J n Θ Θ.source)
    (hΘsymm : ContMDiffOn J I n Θ.symm Θ.target) {x : M} (hx : x ∈ Θ.source) :
    IsLocalDiffeomorphAt I J n Θ x :=
  ⟨Θ.toPartialDiffeomorphOfContMDiffOn hΘ hΘsymm, hx, fun _ _ ↦ rfl⟩

end OpenPartialHomeomorph
