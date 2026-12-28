/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/Point.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.AlgebraicTopology.Singular.Basic

/-!
# The singular chains of a point

The singular chain complex of a one-point space `X`, with coefficients in an object `R` of a
preadditive category, is isomorphic to the alternating constant complex
`ChainComplex.alternatingConst.obj R` (`TauCeti.pointSingularChainIsoAlternatingConst`), and hence
chain homotopy equivalent to `R` placed in degree zero (`TauCeti.pointSingularChainHomotopyEquiv`).
The forward map sends the unique `n`-simplex to the identity of `R`
(`TauCeti.ιChainComplex_pointSingularChainIsoAlternatingConst_hom_f`), and the inverse includes
`R` as its summand (`TauCeti.pointSingularChainIsoAlternatingConst_inv_f`). In every positive even
degree `n`, the outgoing differential is an isomorphism
(`TauCeti.isIso_pointSingularChainComplex_d`), so the cycles vanish
(`TauCeti.isZero_pointSingularChainComplex_cycles`) and `Cₙ(X; R) / Zₙ(X; R) ≅ R`
(`TauCeti.pointCokernelICyclesIso`).

Unlike the vanishing of positive-degree homology, a chain homotopy equivalence survives any
additive functor. Applying `Hom(-, M)` to it computes the singular cohomology of a point with
arbitrary coefficients (`TauCeti.pointSingularCochainHomotopyEquiv`), without projectivity or
injectivity assumptions.

For a nonempty space `Y` and a module `N` over a commutative ring `k`, retracting onto a point
recovers flatness of `N` from flatness of `Cₙ(Y; N) / Zₙ(Y; N)` in any positive even degree
(`TopCat.flat_of_flat_cokernel_iCycles_of_even`).

A point is totally disconnected, so Mathlib identifies its singular chains with the alternating
constant complex on the coefficients summed over the point
(`AlgebraicTopology.singularChainComplexFunctorIsoOfTotallyDisconnectedSpace`), and that complex
contracts onto its degree-zero term (`ChainComplex.alternatingConstHomotopyEquiv`, from the extra
degeneracy `SimplicialObject.Augmented.ExtraDegeneracy.const`). The construction of the
contraction, and of its cochain counterpart, follows the unmerged Tau Ceti pull request
https://github.com/TauCetiProject/TauCeti/pull/20882.

## Main declarations

* `TauCeti.pointSingularChainIsoAlternatingConst`,
  `TauCeti.ιChainComplex_pointSingularChainIsoAlternatingConst_hom_f`, and
  `TauCeti.pointSingularChainIsoAlternatingConst_inv_f`: the isomorphism between the singular
  chains of a one-point space and `ChainComplex.alternatingConst.obj R`, together with its
  degreewise components.
* `TauCeti.isIso_pointSingularChainComplex_d`, `TauCeti.isZero_pointSingularChainComplex_cycles`,
  and `TauCeti.pointCokernelICyclesIso`: in positive even degree `n`, the outgoing differential of
  a one-point space is an isomorphism, its cycles vanish, and `R ≅ Cₙ(X; R) / Zₙ(X; R)`.
* `TauCeti.pointSingularChainHomotopyEquiv`: the chain homotopy equivalence between the singular
  chains of a one-point space and the coefficients in degree zero.
* `TauCeti.ιChainComplex_pointSingularChainHomotopyEquiv_hom_f_zero` and
  `TauCeti.pointSingularChainHomotopyEquiv_inv_f_zero`: the forward map is the augmentation and
  the inverse is the inclusion of the unique vertex.
* `TauCeti.isIso_pointSingularChainHomotopyEquiv_hom_f_zero`: in degree zero the augmentation is
  an isomorphism.
* `TauCeti.pointSingularChainHomotopyEquiv_hom_naturality`: the augmentation is natural in the
  coefficients.
* `TopCat.flat_of_flat_cokernel_iCycles_of_even`: flatness of `Cₙ(Y; N) / Zₙ(Y; N)` in positive
  even degree for a nonempty space `Y` implies flatness of `N`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.1, the homology of a point.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology
open scoped Simplicial

universe w v u

namespace TauCeti

section

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] [HasZeroObject C]
  (R : C) (X : TopCat.{w}) [Unique X]

/-- **The singular chains of a point contract onto the coefficients.** For a one-point space `X`,
the singular chain complex with coefficients in `R` is chain homotopy equivalent to `R` in
degree zero. The forward map is the augmentation and the inverse is the inclusion of the unique
vertex. -/
def pointSingularChainHomotopyEquiv :
    HomotopyEquiv ((TopCat.toSSet.obj X).chainComplex R) ((ChainComplex.single₀ C).obj R) :=
  (HomotopyEquiv.ofIso (singularChainComplexFunctorIsoOfTotallyDisconnectedSpace C R X)).trans
    ((ChainComplex.alternatingConstHomotopyEquiv _).trans
      (HomotopyEquiv.ofIso ((ChainComplex.single₀ C).mapIso (coproductUniqueIso fun _ : X ↦ R))))

end

section AlternatingConst

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  (R : C) (X : TopCat.{w}) [Unique X]

end AlternatingConst

end TauCeti

namespace TopCat

end TopCat
