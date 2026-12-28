/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/Kunneth/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic
public import TauCeti.AlgebraicTopology.Singular.CrossProduct
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# The Künneth theorem for singular homology over a field and with projective homology

For topological spaces `X` and `Y` and coefficient objects `R` and `S`, the homology cross
products `Hₚ(X; R) ⊗ H_q(Y; S) ⟶ Hₙ(X × Y; R ⊗ S)` with `p + q = n`
(`TopCat.singularHomologyCross`) assemble into the **Künneth map**

`⨁_{p + q = n} Hₚ(X; R) ⊗ H_q(Y; S) ⟶ Hₙ(X × Y; R ⊗ S)`,

whose source is the degree `n` part of the tensor product of the graded objects `H(X; R)` and
`H(Y; S)`.  It is the algebraic Künneth map `HomologicalComplex.homologyKunneth` of the singular
chain complexes followed by the map induced by the shuffle map, and it is natural in both spaces
and in both coefficient objects.  Since the shuffle map is a chain homotopy equivalence
(Eilenberg–Zilber), the Künneth map is an isomorphism exactly when the algebraic Künneth map of
the singular chain complexes is.

For modules `M` and `N` over a commutative ring `k`, the algebraic Künneth map is an isomorphism
when the cycles of the singular chain complexes `C(X; M)` and `C(Y; N)` split off their terms and
their homology splits off their cycles
(`HomologicalComplex.isIso_homologyKunneth_of_isSplitMono_of_isSplitEpi`).
This gives the **Künneth theorem**: the cross product induces an isomorphism

`⨁_{p + q = n} Hₚ(X; M) ⊗ H_q(Y; N) ≅ Hₙ(X × Y; M ⊗ N)`.

The splitting hypotheses hold in two standard situations.

* For semisimple modules `M` and `N`, the singular chain modules `Cₙ(X; M) = ⨁ M` and
  `Cₙ(Y; N) = ⨁ N` are semisimple, so every submodule splits off.  Over a commutative semisimple
  ring `k`, for instance a field, every module is semisimple, and with `M = N = k`, along the
  unitor `k ⊗ k ≅ k`, this is the classical form
  `⨁_{p + q = n} Hₚ(X; k) ⊗ H_q(Y; k) ≅ Hₙ(X × Y; k)`.
* When the cycles split off and the homology modules `Hₚ(X; M)` and `H_q(Y; N)` are projective,
  the projection of the cycles onto the homology splits
  (`TopCat.isIso_singularHomologyKunneth_of_projective`).  With projective `M` and `N`, for
  instance `M = N = k`, the singular chain modules are projective
  (`SSet.projective_chainComplex_X`), and the cycles split off in two cases.  Over a principal
  ideal domain the boundaries are submodules of the projective chain modules
  (`HomologicalComplex.isSplitMono_iCycles_of_isPrincipalIdealRing`).  Over any commutative ring
  they split off once the homology is projective, by induction on the degree
  (`ChainComplex.isSplitMono_iCycles_of_projective_homology`).  So over any commutative ring the
  Künneth map is an isomorphism when the homology of `X` and `Y` is projective
  (`TopCat.isIso_singularHomologyKunneth_of_projective_homology`), for instance free, as for
  products of spheres.

Over any commutative ring, with projective coefficients, it follows that `Hₙ(X × Y; M ⊗ N)` is
free whenever the homology modules of `X` and `Y` are, of rank
`∑_{p + q = n} rank Hₚ(X; M) · rank H_q(Y; N)`, and of finite rank when the factors have finite
rank.

## Main definitions and results

* `TopCat.singularHomologyKunneth`: the Künneth map, characterized on summands by
  `TopCat.ι_singularHomologyKunneth`.
* `TopCat.singularHomologyKunneth_naturality` and
  `TopCat.singularHomologyKunneth_coefficient_naturality`: naturality in the spaces and in the
  coefficients.
* `TopCat.isIso_singularHomologyKunneth_iff`: the Künneth map is an isomorphism exactly when the
  algebraic Künneth map of the singular chain complexes is.
* `TopCat.singularHomologyKunnethIso`: the Künneth isomorphism when the cycles and the homology of
  the singular chain complexes split off, for instance for all coefficient modules over a field.
* `TopCat.isIso_singularHomologyKunneth_of_projective`: the Künneth theorem when the cycles split
  off and the homology is projective.
* `TopCat.isIso_singularHomologyKunneth_of_projective_homology`: the Künneth theorem over any
  commutative ring, for projective coefficients and projective homology.
* `TopCat.isSplitMono_singularHomologyKunneth`: the Künneth map is a split monomorphism when the
  cycles split off, for instance over a principal ideal domain.
* `TopCat.singularHomologyKunnethUnitIso`: its form `⨁ Hₚ(X; k) ⊗ H_q(Y; k) ≅ Hₙ(X × Y; k)`
  with coefficients in the ring itself.
* `TopCat.eq_top_of_forall_singularHomologyCross_mem`: when the Künneth map is onto, a submodule
  of `Hₙ(X × Y; k)` containing every cross product is everything.
* `TopCat.isZero_singularHomology_tensor`: over a commutative semisimple ring, a product of spaces
  with vanishing positive-degree homology has vanishing positive-degree homology.
* `TopCat.free_singularHomology_tensor`, `TopCat.rank_singularHomology_tensor` and
  `TopCat.finrank_singularHomology_tensor`: the homology of a product of spaces with free homology,
  over any commutative ring; `TopCat.free_singularHomology_tensor_unit` is the freeness with
  coefficients in the ring itself.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.B, the Künneth formula.
* C. Weibel, *An Introduction to Homological Algebra*, Section 3.6, the Künneth formula.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex

universe w v u

namespace TopCat

section General

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]

section Kunneth

variable (X Y : TopCat.{w}) (R S : C) (n : ℕ)
  [∀ p, PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((toSSet.obj X).chainComplex R).homology p))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).cycles q))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).X ((ComplexShape.down ℕ).prev q)))]

/-- **The Künneth map** `⨁_{p + q = n} Hₚ(X; R) ⊗ H_q(Y; S) ⟶ Hₙ(X × Y; R ⊗ S)`, whose
restriction to the summand `Hₚ(X; R) ⊗ H_q(Y; S)` is the homology cross product
`TopCat.singularHomologyCross`. -/
def singularHomologyKunneth :
    GradedObject.Monoidal.tensorObj (fun p ↦ ((singularHomologyFunctor C p).obj R).obj X)
        (fun q ↦ ((singularHomologyFunctor C q).obj S).obj Y) n ⟶
      ((singularHomologyFunctor C n).obj (R ⊗ S)).obj (X ⊗ Y) :=
  homologyKunneth ((toSSet.obj X).chainComplex R) ((toSSet.obj Y).chainComplex S) n ≫
    homologyMap (shuffle X Y R S) n

/-- The Künneth map is the algebraic Künneth map of the singular chain complexes followed by the
map induced by the shuffle map. -/
lemma singularHomologyKunneth_def :
    singularHomologyKunneth X Y R S n =
      homologyKunneth ((toSSet.obj X).chainComplex R) ((toSSet.obj Y).chainComplex S) n ≫
        homologyMap (shuffle X Y R S) n :=
  (rfl)

/-- The Künneth map restricts to the homology cross product on each summand. -/
@[reassoc (attr := simp)]
lemma ι_singularHomologyKunneth (p q : ℕ) (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ ((singularHomologyFunctor C p).obj R).obj X)
        (fun q ↦ ((singularHomologyFunctor C q).obj S).obj Y) p q n h ≫
      singularHomologyKunneth X Y R S n = singularHomologyCross X Y R S p q n h :=
  (ι_homologyKunneth_assoc ((toSSet.obj X).chainComplex R) ((toSSet.obj Y).chainComplex S) n p q h
    _).trans (singularHomologyCross_def X Y R S p q n h).symm

end Kunneth

section Naturality

end Naturality

end General

section Split

variable {k : Type w} [CommRing k]

section

variable (X Y : TopCat.{w}) (M N : ModuleCat.{w} k)
  [∀ p, IsSplitMono (((toSSet.obj X).chainComplex M).iCycles p)]
  [∀ p, IsSplitEpi (((toSSet.obj X).chainComplex M).homologyπ p)]
  [∀ q, IsSplitMono (((toSSet.obj Y).chainComplex N).iCycles q)]
  [∀ q, IsSplitEpi (((toSSet.obj Y).chainComplex N).homologyπ q)]

end

variable [IsSemisimpleRing k]

end Split

section Free

variable {k : Type w} [CommRing k]
  (X Y : TopCat.{w}) (M N : ModuleCat.{w} k) [Module.Projective k M] [Module.Projective k N]
  [∀ p, Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) p).obj M).obj X)]
  [∀ q, Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj N).obj Y)]

variable [∀ p, Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) p).obj M).obj X)]
  [∀ q, Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj N).obj Y)]

end Free

section FreeUnit

variable {k : Type w} [CommRing k] (X Y : TopCat.{w})
  [∀ p, Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) p).obj
    (ModuleCat.of k k)).obj X)]
  [∀ q, Module.Free k (((singularHomologyFunctor (ModuleCat.{w} k) q).obj
    (ModuleCat.of k k)).obj Y)]

end FreeUnit

section Span

open TensorProduct

variable {k : Type w} [CommRing k]

end Span

end TopCat
