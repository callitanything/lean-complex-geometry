/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/CrossProduct.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.EilenbergZilber
public import TauCeti.AlgebraicTopology.Singular.KoszulBraiding
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic

/-!
# The cross product in singular homology

For topological spaces `X` and `Y` and coefficient objects `R` and `S`, the homology cross
product is the morphism

`Hₚ(X; R) ⊗ H_q(Y; S) ⟶ Hₙ(X × Y; R ⊗ S)`, for `p + q = n`.

It is the cross product `HomologicalComplex.homologyCross` of the singular chain complexes,
`Hₚ(C(X; R)) ⊗ H_q(C(Y; S)) ⟶ Hₙ(C(X; R) ⊗ C(Y; S))`, followed by the map on homology induced
by the Eilenberg–Mac Lane shuffle map `C(X; R) ⊗ C(Y; S) ⟶ C(X × Y; R ⊗ S)`.  On classes of
cycles `a` and `b` it is the class of the shuffle product `a × b`.  It is natural in both spaces
and in both coefficient objects.  As for `HomologicalComplex.homologyCross`, each declaration
only assumes that tensoring preserves cokernels for the three objects the construction uses:
`tensorLeft` of `Hₚ(C(X; R))`, and `tensorRight` of the cycles `Z_q(C(Y; S))` and of the chains
`C_{q+1}(Y; S)`.  For `ModuleCat` these are found by instance search.

By the Eilenberg–Zilber theorem the shuffle map is a chain homotopy equivalence with homotopy
inverse the Alexander–Whitney map, so the map induced by Alexander–Whitney on homology recovers
the algebraic cross product (`TopCat.singularHomologyCross_comp_homologyMap_alexanderWhitney`).
So the Künneth theorem over a field, that the direct sum over all `p + q = n` of the homology
cross products `Hₚ(X; k) ⊗ H_q(Y; k) ⟶ Hₙ(X × Y; k)` is an isomorphism, reduces to the
corresponding statement for the direct sum of the algebraic cross products of the singular chain
complexes.

The class of a point is a unit for the cross product: for a point `y` of `Y`, the cross product
`a × [y]` is the image of `a` under the inclusion `X → X × Y`, `x ↦ (x, y)`, with the coefficients
`R ≅ R ⊗ 𝟙_ C` (`TopCat.singularHomology₀Section_singularHomologyCross`). On chains, the shuffle
product of a singular simplex with a vertex projects back onto the simplex.

The cross product is associative: the map induced by the associators of the spaces and of the
coefficients sends `(a × b) × c` to `a × (b × c)`, with no sign
(`TopCat.singularHomologyCross_assoc`).  Under the Eilenberg–Zilber isomorphisms this is the
coassociativity of the Alexander–Whitney map (`TopCat.alexanderWhitney_coassoc`) together with
the associativity of the algebraic cross product (`HomologicalComplex.homologyCross_assoc`).
Since it involves the cross products of the intermediate complexes `C(X; R) ⊗ C(Y; S)` and
`C(Y; S) ⊗ C(Z; T)`, this statement assumes that tensoring with any object preserves cokernels,
as in `ModuleCat`.  It makes iterated cross products independent of the bracketing.

In a braided coefficient category the cross product is graded commutative: the swap
`X × Y ⟶ Y × X`, together with the coefficient braiding `R ⊗ S ⟶ S ⊗ R`, sends `a × b` to
`(-1)^(p * q) b × a` for `a ∈ Hₚ(X; R)` and `b ∈ H_q(Y; S)`
(`TopCat.singularHomologyCross_comp_map_braiding`).  At chain level, the shuffle map commutes
with the interchange of factors, with the Koszul sign (`TopCat.tensorBraiding_hom_comp_shuffle`); on
homology this sign is that of the algebraic cross product
(`ChainComplex.homologyCross_comp_homologyMap_tensorBraiding_hom`).  With
coefficients in the monoidal unit, such as `k` in `ModuleCat k`, and `𝟙_ C ⊗ 𝟙_ C` identified
with `𝟙_ C` through the left unitor, the statement needs no coefficient braiding
(`TopCat.singularHomologyCross_comp_map_leftUnitor_comp_map_braiding`).

## Main definitions and results

* `TopCat.singularHomologyCross`: the homology cross product.
* `TopCat.homologyπ_tensorHom_singularHomologyCross`: its value on classes of cycles.
* `TopCat.singularHomologyCross_naturality` and
  `TopCat.singularHomologyCross_coefficient_naturality`: naturality in the spaces and in the
  coefficients.
* `TopCat.singularHomology₀Section_singularHomologyCross`: the cross product with the class of a
  point is the inclusion of the first factor at that point.
* `TopCat.singularHomologyCross_comp_homologyMap_alexanderWhitney`: under the Eilenberg–Zilber
  isomorphism, the homology cross product is the cross product of the singular chain complexes.
* `TopCat.singularHomologyCross_assoc`: associativity of the homology cross product.
* `TopCat.singularHomologyCross_comp_map_braiding` and
  `TopCat.singularHomologyCross_comp_map_leftUnitor_comp_map_braiding`: graded commutativity of
  the homology cross product.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.B, the cross product in homology.
* S. Eilenberg and J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex

universe w v u

namespace TopCat

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]

/-- **The homology cross product** `Hₚ(X; R) ⊗ H_q(Y; S) ⟶ Hₙ(X × Y; R ⊗ S)` for `p + q = n`:
the cross product of the singular chain complexes followed by the shuffle map. -/
def singularHomologyCross (X Y : TopCat.{w}) (R S : C) (p q n : ℕ) (h : p + q = n)
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((toSSet.obj X).chainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S).X ((ComplexShape.down ℕ).prev q)))] :
    ((singularHomologyFunctor C p).obj R).obj X ⊗ ((singularHomologyFunctor C q).obj S).obj Y ⟶
      ((singularHomologyFunctor C n).obj (R ⊗ S)).obj (X ⊗ Y) :=
  homologyCross ((toSSet.obj X).chainComplex R) ((toSSet.obj Y).chainComplex S) p q n h ≫
    homologyMap (shuffle X Y R S) n

/-- The homology cross product is the cross product of the singular chain complexes followed by
the map induced by the shuffle map. -/
lemma singularHomologyCross_def (X Y : TopCat.{w}) (R S : C) (p q n : ℕ) (h : p + q = n)
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((toSSet.obj X).chainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S).X ((ComplexShape.down ℕ).prev q)))] :
    singularHomologyCross X Y R S p q n h =
      homologyCross ((toSSet.obj X).chainComplex R) ((toSSet.obj Y).chainComplex S) p q n h ≫
        homologyMap (shuffle X Y R S) n :=
  (rfl)

/-- **Naturality of the homology cross product** in both coefficient objects. -/
@[reassoc]
lemma singularHomologyCross_coefficient_naturality (X Y : TopCat.{w}) {R S R' S' : C}
    (φ : R ⟶ R') (ψ : S ⟶ S') (p q n : ℕ) (h : p + q = n)
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((toSSet.obj X).chainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S).X ((ComplexShape.down ℕ).prev q)))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((toSSet.obj X).chainComplex R').homology p))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S').cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y).chainComplex S').X ((ComplexShape.down ℕ).prev q)))] :
    (((singularHomologyFunctor C p).map φ).app X ⊗ₘ ((singularHomologyFunctor C q).map ψ).app Y) ≫
        singularHomologyCross X Y R' S' p q n h =
      singularHomologyCross X Y R S p q n h ≫
        ((singularHomologyFunctor C n).map (φ ⊗ₘ ψ)).app (X ⊗ Y) := by
  -- `Hₙ(-; φ)` is by definition the homology of the induced chain map, so the statement is the
  -- naturality of the algebraic cross product followed by that of the shuffle map.
  have hsh : HomologicalComplex.tensorHom (((SSet.chainComplexFunctor C).map φ).app (toSSet.obj X))
      (((SSet.chainComplexFunctor C).map ψ).app (toSSet.obj Y)) ≫ shuffle X Y R' S' =
        shuffle X Y R S ≫ ((SSet.chainComplexFunctor C).map (φ ⊗ₘ ψ)).app (toSSet.obj (X ⊗ Y)) :=
    shuffle_coefficient_naturality X Y φ ψ
  have := homologyCross_naturality_assoc (((SSet.chainComplexFunctor C).map φ).app (toSSet.obj X))
    (((SSet.chainComplexFunctor C).map ψ).app (toSSet.obj Y)) p q n h
    (homologyMap (shuffle X Y R' S') n)
  rw [← homologyMap_comp, hsh, homologyMap_comp] at this
  exact this.trans (Category.assoc _ _ _).symm

section Associativity

variable [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]

variable (X Y Z : TopCat.{w}) (R S T : C) (p q r pq qr n : ℕ)
  (hpq : p + q = pq) (hqr : q + r = qr) (hn : pq + r = n) (hn' : p + qr = n)

end Associativity

section Braided

variable [BraidedCategory C]

variable (X Y : TopCat.{w}) (R S : C) (p q n : ℕ) (h : p + q = n)
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((toSSet.obj X).chainComplex R).homology p))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).X ((ComplexShape.down ℕ).prev q)))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((toSSet.obj Y).chainComplex S).homology q))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj X).chainComplex R).cycles p))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj X).chainComplex R).X ((ComplexShape.down ℕ).prev p)))]

end Braided

end TopCat
