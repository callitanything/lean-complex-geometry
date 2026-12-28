/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Cohomology/Cup/Relative.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Algebra.Homology.Monoidal.KoszulBraiding
public import TauCeti.AlgebraicTopology.Cohomology.Cross.Product
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Pair
public import TauCeti.AlgebraicTopology.Singular.AlexanderWhitney.RelativeCup
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

/-!
# Relative cup and cross products in singular cohomology

Relative cup products are cup products along the descents of the Alexander–Whitney diagonal to
relative chains (`TauCeti/AlgebraicTopology/Singular/AlexanderWhitney/RelativeCup.lean`).

* **Absolute–relative product.**  For a pair `(X, A)`, a cochain on `X` cupped with a cochain
  vanishing on `A` vanishes on `A`.  This gives `TopPair.singularCup :
  Hᵖ(X; R, M) × H^q(X, A; S, N) ⟶ Hⁿ(X, A; T, L)`, which needs no hypothesis on `A`.  It is
  associative and unital, so it makes `H*(X, A)` a module over `H*(X)`; it is natural in maps of
  pairs and maps to the absolute cup product under `H*(X, A) ⟶ H*(X)`.  It is graded commutative:
  the cup product `b ⌣ a` of a relative class `b` of degree `q` and an absolute class `a` of
  degree `p`, along the relative Alexander–Whitney diagonal with the relative factor first, is
  `(-1)^(p q) a ⌣ b`.
* **Relative cup product.**  For subsets `U` and `V` of `X`, a cochain vanishing on `U` cupped with
  a cochain vanishing on `V` vanishes on the chains `C(U) + C(V)` of the singular simplices lying
  in `U` or in `V`, but not in general on the chains of `U ∪ V`.  When `U` and `V` are open in
  `U ∪ V`, the small-chain theorem shows that restricting cochains from `C(X, U ∪ V)` to
  `C(X)/(C(U) + C(V))` is an isomorphism on cohomology.  Its inverse gives
  `TopCat.singularRelativeCup : Hᵖ(X, U) × H^q(X, V) ⟶ Hⁿ(X, U ∪ V)`, natural in maps carrying `U`
  and `V` into `U'` and `V'`, and mapping to the absolute cup product.  Some such hypothesis is
  needed: for arbitrary subsets the singular cochains vanishing on `U ∪ V` need not compute the
  cohomology of the quotient by `C(U) + C(V)`.
* **Relative cross product.**  For open `A ⊆ X` and `B ⊆ Y`, the cross product
  `TauCeti.singularRelativeCross : Hᵖ(X, A) × H^q(Y, B) ⟶ Hⁿ(X × Y, A × Y ∪ X × B)` is the relative
  cup product of the pullbacks along the two projections, where `A × Y` and `X × B` are the
  preimages of `A` and `B`.  It is natural in both pairs and maps to the absolute cross product
  `TauCeti.singularCross`.  When `A` and `B` are the complements of the zero sections of two
  vector bundles, this is the pairing on the cohomology of their Thom pairs.
* **Relative cup product of pulled-back classes.**  For maps `f₁ : X ⟶ Y₁`, `f₂ : X ⟶ Y₂` and open
  `A₁ ⊆ Y₁`, `A₂ ⊆ Y₂`, `TopCat.singularRelativeCupPullback` pairs `Hᵖ(Y₁, A₁)` and `H^q(Y₂, A₂)`
  into `Hⁿ(X, Z)` for any `Z ⊆ f₁⁻¹(A₁) ∪ f₂⁻¹(A₂)`, by the relative cup product of the
  pull-backs.  It specializes to the relative cross product, and to the product of classes of the
  Thom pairs of two vector bundles over a common base, a class of the Thom pair of their direct
  sum.

## Main definitions and results

* `TopPair.d_comp_cupCochain_rightAlexanderWhitneyDiagonal`: the Leibniz rule against a
  relative cocycle.
* `TopPair.singularChainComplexMap_f_cupCochain_rightAlexanderWhitneyDiagonal`: the cup product of
  absolute and relative cochains is natural in maps of pairs.
* `TopPair.singularCup`, with `TopPair.singularCup_homologyπ` computing it on classes of cocycles,
  `TopPair.singularCohomologyπ_singularCup` its compatibility with the absolute cup product,
  `TopPair.singularCup_naturality`, the module laws `TopPair.singularCup_assoc` and
  `TopPair.singularCup_constSingularCocycle_left`, and graded commutativity
  `TopPair.singularCup_gradedComm`.
* `TopCat.singularRelativeCup`, characterized by
  `TopCat.homologyMap_cochainComplexMap_singularRelativeCup`, with
  `TopCat.singularCohomologyπ_singularRelativeCup` and `TopCat.singularRelativeCup_naturality`;
  `TopCat.singularCup_mem_range_singularCohomologyπ`: the cup product of classes coming from
  `Hᵖ(X, U)` and `H^q(X, V)` comes from `Hⁿ(X, U ∪ V)`.
* `TopCat.singularCup_eq_zero_of_union_eq_univ`: classes restricting to `0` on the two sets `U` and
  `V` of an open cover of `X` have zero cup product.
  In the cohomology ring `⨁ n, Hⁿ(X; k)`, classes whose components restrict to `0` on `U` and
  on `V` have zero product (`TopCat.singularCohomology_mul_eq_zero_of_union_eq_univ`).
* `TauCeti.singularRelativeCross`, with `TauCeti.singularRelativeCross_apply`,
  `TauCeti.singularCohomologyπ_singularRelativeCross` and
  `TauCeti.singularRelativeCross_naturality`.
* `TopCat.singularRelativeCupPullback`, the relative cup product of classes pulled back along two
  maps `f₁ : X ⟶ Y₁` and `f₂ : X ⟶ Y₂`, restricted to a subset of the union of the preimages, with
  its naturality in the source (`TopCat.singularCohomologyMap_singularRelativeCupPullback`) and
  the targets (`TopCat.singularRelativeCupPullback_singularCohomologyMap`) and its image in
  absolute cohomology (`TopCat.singularCohomologyπ_singularRelativeCupPullback`).  The relative
  cross product is its case of the two projections of a product
  (`TauCeti.singularRelativeCross_eq_singularRelativeCupPullback`).  With coefficients in a
  commutative ring, its Kronecker pairing with the image of a homology cross product is the
  product of the Kronecker pairings
  (`TopCat.singularKronecker_singularRelativeCupPullback_fst_snd_singularHomologyCross`), a case
  of the same statement for any diagonal of the chain coefficients
  (`TopCat.singularKronecker_singularRelativeCupPullback_fst_snd_of_map_eq_singularHomologyCross`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, the relative cup products `Hᵏ(X) × Hˡ(X, A) ⟶ Hᵏ⁺ˡ(X, A)` and
  `Hᵏ(X, A) × Hˡ(X, B) ⟶ Hᵏ⁺ˡ(X, A ∪ B)` for `A` and `B` open, and the relative cross product
  `Hᵏ(X, A) × Hˡ(Y, B) ⟶ Hᵏ⁺ˡ(X × Y, A × Y ∪ X × B)` for `A` and `B` open.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex

universe w v u

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T M N L : C}

namespace TopPair

/-! ### The action of absolute cohomology on relative cohomology -/

section Cochain

variable {k : Type*} [CommSemiring k] [Linear k C] [MonoidalLinear k C]

variable {R₁ R₂ T₁₂ T₂₃ M₁ M₂ M₃ M₁₂ M₂₃ : C}

end Cochain

variable (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]

section Laws

variable {R₁ R₂ T₁₂ T₂₃ M₁ M₂ M₃ M₁₂ M₂₃ : C}

end Laws

section GradedComm

variable [BraidedCategory C]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight X)]

end GradedComm

end TopPair

namespace TopCat

/-! ### The relative cup product of an excisive couple -/

variable (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C] {X Y : TopCat.{w}}

/-- **The relative cup product** `Hᵖ(X, U; R, M) × H^q(X, V; S, N) ⟶ Hⁿ(X, U ∪ V; T, L)` for
subsets `U` and `V` of `X` which are open in `U ∪ V`, and `p + q = n`: the cup product along the
relative Alexander–Whitney diagonal `TopCat.relativeAlexanderWhitneyDiagonal U V u` and the pairing
`μ : M ⊗ N ⟶ L`, which lands in the cohomology of the chains of `X` relative to its singular
simplices lying in `U` or in `V`, followed by the inverse of the small-chain isomorphism with the
cohomology of `(X, U ∪ V)` (`TopCat.homologyMap_cochainComplexMap_singularRelativeCup`). -/
def singularRelativeCup (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (U V : Set X)
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))
    (p q n : ℕ) (h : p + q = n) :
    (TopPair.ofSubset U).singularCohomology R k M p →ₗ[k]
      (TopPair.ofSubset V).singularCohomology S k N q →ₗ[k]
        (TopPair.ofSubset (U ∪ V)).singularCohomology T k L n :=
  have := isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion T k L U V hU hV n
  (TauCeti.ChainComplex.cup k (relativeAlexanderWhitneyDiagonal U V u) μ p q n h).compr₂
    (inv (homologyMap (SSetPair.cochainComplexMap (R := T) (k := k) (M := L)
      (smallSingularSubcomplexPairToUnion U V)) n)).hom

/-- The relative cup product is characterized by its image under the small-chain isomorphism: the
cup product along the relative Alexander–Whitney diagonal. -/
@[simp]
lemma homologyMap_cochainComplexMap_singularRelativeCup (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    (U V : Set X) (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V)))
    (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset U).singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q) :
    homologyMap (SSetPair.cochainComplexMap (R := T) (k := k) (M := L)
        (smallSingularSubcomplexPairToUnion U V)) n
        (singularRelativeCup k u μ U V hU hV p q n h a b) =
      TauCeti.ChainComplex.cup k (relativeAlexanderWhitneyDiagonal U V u) μ p q n h a b := by
  have := isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion T k L U V hU hV n
  simp [singularRelativeCup]


/-- **Compatibility with the absolute cup product**: the image in `Hⁿ(X)` of the relative cup
product of `a ∈ Hᵖ(X, U)` and `b ∈ H^q(X, V)` is the cup product of the images of `a` in `Hᵖ(X)` and
of `b` in `H^q(X)`. -/
@[simp]
lemma singularCohomologyπ_singularRelativeCup (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (U V : Set X)
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))
    (p q n : ℕ) (h : p + q = n) (a : (TopPair.ofSubset U).singularCohomology R k M p)
    (b : (TopPair.ofSubset V).singularCohomology S k N q) :
    (TopPair.ofSubset (U ∪ V)).singularCohomologyπ T k L n
        (singularRelativeCup k u μ U V hU hV p q n h a b) =
      X.singularCup k u μ p q n h ((TopPair.ofSubset U).singularCohomologyπ R k M p a)
        ((TopPair.ofSubset V).singularCohomologyπ S k N q b) := by
  -- The map to absolute cohomology factors through the small-chain isomorphism.
  have hπ : (TopPair.ofSubset (U ∪ V)).singularCohomologyπ T k L n =
      homologyMap (K := ((TopPair.ofSubset (U ∪ V)).singularChainComplex T).linearYonedaObj k L)
        (L := ((toSSet.obj X).chainComplex T).linearYonedaObj k L)
        ((TauCeti.ChainComplex.linearYonedaFunctor k L).map
          ((X.smallSingularSubcomplex ![U, V]).pair.chainComplexπ T ≫
            SSetPair.chainComplexMap (smallSingularSubcomplexPairToUnion U V) T).op) n := by
    rw [chainComplexπ_smallSingularSubcomplexPairToUnion, TopPair.singularCohomologyπ,
      TopPair.singularCochainComplexShortComplex_f_eq]
    -- The two sides now differ only in the implicit source and target of `homologyMap`, written
    -- as the cochain complexes of the pair on the left and as `linearYonedaObj` on the right;
    -- `TopPair.singularCochainComplex` is by definition `linearYonedaObj` of the relative chains.
    rfl
  rw [hπ]
  refine (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_comp_apply _ _ n _).trans ?_
  rw [homologyMap_cochainComplexMap_singularRelativeCup, TauCeti.singularCup_def]
  exact (TauCeti.ChainComplex.cup_naturality (relativeAlexanderWhitneyDiagonal U V u) μ
    (X.alexanderWhitneyDiagonal u) _ _ _ (chainComplexπ_relativeAlexanderWhitneyDiagonal U V u)
    p q n h a b).symm

/-- **Naturality of the relative cup product** in maps `f : X ⟶ Y` carrying `U` into `U'` and `V`
into `V'`. -/
lemma singularRelativeCup_naturality (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) {U V : Set X}
    {U' V' : Set Y} (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V)))
    (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V))) (hU' : IsOpen ((↑) ⁻¹' U' : Set ↥(U' ∪ V')))
    (hV' : IsOpen ((↑) ⁻¹' V' : Set ↥(U' ∪ V'))) (f : X ⟶ Y) (hfU : Set.MapsTo f U U')
    (hfV : Set.MapsTo f V V') (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset U').singularCohomology R k M p)
    (b : (TopPair.ofSubset V').singularCohomology S k N q) :
    singularRelativeCup k u μ U V hU hV p q n h
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hfU) p a)
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f hfV) q b) =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap f (hfU.union_union hfV)) n
        (singularRelativeCup k u μ U' V' hU' hV' p q n h a b) := by
  have := isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion T k L U V hU hV n
  apply (ModuleCat.mono_iff_injective (homologyMap (SSetPair.cochainComplexMap (R := T) (k := k)
    (M := L) (smallSingularSubcomplexPairToUnion U V)) n)).1 inferInstance
  -- The small-chain isomorphisms are natural in `f`.
  have hc : TopPair.singularCohomologyMap (TopPair.ofSubsetMap f (hfU.union_union hfV)) n ≫
      homologyMap (SSetPair.cochainComplexMap (R := T) (k := k) (M := L)
        (smallSingularSubcomplexPairToUnion U V)) n =
      homologyMap (SSetPair.cochainComplexMap (R := T) (k := k) (M := L)
          (smallSingularSubcomplexPairToUnion U' V')) n ≫
        homologyMap (SSetPair.cochainComplexMap (R := T) (k := k) (M := L)
          (smallSingularSubcomplexPairMap f hfU hfV)) n := by
    rw [TopPair.singularCohomologyMap_eq, ← homologyMap_comp, ← homologyMap_comp,
      ← SSetPair.cochainComplexMap_comp, ← SSetPair.cochainComplexMap_comp,
      smallSingularSubcomplexPairToUnion_comp_ofSubsetMap]
  rw [homologyMap_cochainComplexMap_singularRelativeCup, ← ConcreteCategory.comp_apply, hc,
    ConcreteCategory.comp_apply, homologyMap_cochainComplexMap_singularRelativeCup]
  exact TauCeti.ChainComplex.cup_naturality _ μ _ _ _ _
    (relativeAlexanderWhitneyDiagonal_naturality f hfU hfV u) p q n h a b

/-! ### Relative cup products of pulled-back classes -/

section Pullback

variable {X' Y₁ Y₂ Y₁' Y₂' : TopCat.{w}}

/-- **The relative cup product of pulled-back classes.** For continuous maps `f₁ : X ⟶ Y₁` and
`f₂ : X ⟶ Y₂`, open sets `A₁ ⊆ Y₁` and `A₂ ⊆ Y₂`, and a subset `Z ⊆ X` contained in
`f₁⁻¹(A₁) ∪ f₂⁻¹(A₂)`, this is the pairing
`Hᵖ(Y₁, A₁; R, M) × H^q(Y₂, A₂; S, N) ⟶ Hⁿ(X, Z; T, L)`, `p + q = n`, sending `(a, b)` to the
restriction to `(X, Z)` of the relative cup product (`TopCat.singularRelativeCup`) of
`f₁^* a ∈ Hᵖ(X, f₁⁻¹(A₁))` and `f₂^* b ∈ H^q(X, f₂⁻¹(A₂))`. The preimages are open, so the
relative cup product applies. For the two projections of a product and `Z` the union of the
preimages, this is the relative cross product `TauCeti.singularRelativeCross`
(`TauCeti.singularRelativeCross_eq_singularRelativeCupPullback`); for the two
projections of the direct sum of two vector bundles and `Z` its nonzero vectors, it is the
product of classes of the two Thom pairs. -/
def singularRelativeCupPullback (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂)
    {A₁ : Set Y₁} {A₂ : Set Y₂} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) {Z : Set X}
    (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) (p q n : ℕ) (h : p + q = n) :
    (TopPair.ofSubset A₁).singularCohomology R k M p →ₗ[k]
      (TopPair.ofSubset A₂).singularCohomology S k N q →ₗ[k]
        (TopPair.ofSubset Z).singularCohomology T k L n :=
  ((singularRelativeCup k u μ (f₁ ⁻¹' A₁) (f₂ ⁻¹' A₂)
    ((hA₁.preimage f₁.hom.continuous).preimage continuous_subtypeVal)
    ((hA₂.preimage f₂.hom.continuous).preimage continuous_subtypeVal) p q n h).compl₁₂
    (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f₁ (Set.mapsTo_preimage _ _)) p).hom
    (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f₂ (Set.mapsTo_preimage _ _)) q).hom
    ).compr₂
    (TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (𝟙 X) (Set.mapsTo_iff_subset_preimage.2 hZ)) n).hom

/-- The relative cup product of pulled-back classes is the restriction of the relative cup product
of the pull-backs. -/
lemma singularRelativeCupPullback_apply (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (f₁ : X ⟶ Y₁)
    (f₂ : X ⟶ Y₂) {A₁ : Set Y₁} {A₂ : Set Y₂} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) {Z : Set X}
    (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A₁).singularCohomology R k M p)
    (b : (TopPair.ofSubset A₂).singularCohomology S k N q) :
    singularRelativeCupPullback k u μ f₁ f₂ hA₁ hA₂ hZ p q n h a b =
      TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (𝟙 X) (Set.mapsTo_iff_subset_preimage.2 hZ)) n
        (singularRelativeCup k u μ (f₁ ⁻¹' A₁) (f₂ ⁻¹' A₂)
          ((hA₁.preimage f₁.hom.continuous).preimage continuous_subtypeVal)
          ((hA₂.preimage f₂.hom.continuous).preimage continuous_subtypeVal) p q n h
          (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f₁ (Set.mapsTo_preimage _ _)) p a)
          (TopPair.singularCohomologyMap (TopPair.ofSubsetMap f₂ (Set.mapsTo_preimage _ _)) q
            b)) :=
  (rfl)

/-- **Naturality in the source**: pulling back the relative cup product of pulled-back classes
along a map `φ : (X', Z') ⟶ (X, Z)` gives the relative cup product of the classes pulled back
along `φ ≫ f₁` and `φ ≫ f₂`. -/
lemma singularCohomologyMap_singularRelativeCupPullback (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂) {A₁ : Set Y₁} {A₂ : Set Y₂} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂)
    {Z : Set X} (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) (φ : X' ⟶ X) {Z' : Set X'}
    (hφ : Set.MapsTo φ Z' Z) (hZ' : Z' ⊆ (φ ≫ f₁) ⁻¹' A₁ ∪ (φ ≫ f₂) ⁻¹' A₂) (p q n : ℕ)
    (h : p + q = n)
    (a : (TopPair.ofSubset A₁).singularCohomology R k M p)
    (b : (TopPair.ofSubset A₂).singularCohomology S k N q) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap φ hφ) n
        (singularRelativeCupPullback k u μ f₁ f₂ hA₁ hA₂ hZ p q n h a b) =
      singularRelativeCupPullback k u μ (φ ≫ f₁) (φ ≫ f₂) hA₁ hA₂ hZ' p q n h a b := by
  have hφ₁ : Set.MapsTo φ ((φ ≫ f₁) ⁻¹' A₁) (f₁ ⁻¹' A₁) := fun _ hx ↦ hx
  have hf₁ : TopPair.ofSubsetMap (φ ≫ f₁) (Set.mapsTo_preimage _ A₁) =
      TopPair.ofSubsetMap φ hφ₁ ≫ TopPair.ofSubsetMap f₁ (Set.mapsTo_preimage _ _) :=
    TopPair.ofSubsetMap_comp _ _ _ _ _
  have hφ₂ : Set.MapsTo φ ((φ ≫ f₂) ⁻¹' A₂) (f₂ ⁻¹' A₂) := fun _ hx ↦ hx
  have hf₂ : TopPair.ofSubsetMap (φ ≫ f₂) (Set.mapsTo_preimage _ A₂) =
      TopPair.ofSubsetMap φ hφ₂ ≫ TopPair.ofSubsetMap f₂ (Set.mapsTo_preimage _ _) :=
    TopPair.ofSubsetMap_comp _ _ _ _ _
  rw [singularRelativeCupPullback_apply, singularRelativeCupPullback_apply, hf₁, hf₂,
    TopPair.singularCohomologyMap_comp_apply, TopPair.singularCohomologyMap_comp_apply,
    singularRelativeCup_naturality k u μ
      ((hA₁.preimage (φ ≫ f₁).hom.continuous).preimage continuous_subtypeVal)
      ((hA₂.preimage (φ ≫ f₂).hom.continuous).preimage continuous_subtypeVal)
      ((hA₁.preimage f₁.hom.continuous).preimage continuous_subtypeVal)
      ((hA₂.preimage f₂.hom.continuous).preimage continuous_subtypeVal) φ hφ₁ hφ₂,
    ← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply]
  congr 3
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
    (by rw [Category.comp_id, Category.id_comp])

/-- **Naturality in the targets**: the relative cup product of pulled-back classes of
`g₁^* a` and `g₂^* b`, for maps `g₁ : (Y₁', A₁') ⟶ (Y₁, A₁)` and `g₂ : (Y₂', A₂') ⟶ (Y₂, A₂)`, is
the relative cup product of `a` and `b` pulled back along `f₁ ≫ g₁` and `f₂ ≫ g₂`. -/
lemma singularRelativeCupPullback_singularCohomologyMap (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    (f₁ : X ⟶ Y₁') (f₂ : X ⟶ Y₂') (g₁ : Y₁' ⟶ Y₁) (g₂ : Y₂' ⟶ Y₂) {A₁ : Set Y₁} {A₂ : Set Y₂}
    {A₁' : Set Y₁'} {A₂' : Set Y₂'} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) (hA₁' : IsOpen A₁')
    (hA₂' : IsOpen A₂') (hg₁ : Set.MapsTo g₁ A₁' A₁) (hg₂ : Set.MapsTo g₂ A₂' A₂) {Z : Set X}
    (hZ : Z ⊆ f₁ ⁻¹' A₁' ∪ f₂ ⁻¹' A₂') (hZ' : Z ⊆ (f₁ ≫ g₁) ⁻¹' A₁ ∪ (f₂ ≫ g₂) ⁻¹' A₂)
    (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A₁).singularCohomology R k M p)
    (b : (TopPair.ofSubset A₂).singularCohomology S k N q) :
    singularRelativeCupPullback k u μ f₁ f₂ hA₁' hA₂' hZ p q n h
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap g₁ hg₁) p a)
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap g₂ hg₂) q b) =
      singularRelativeCupPullback k u μ (f₁ ≫ g₁) (f₂ ≫ g₂) hA₁ hA₂ hZ' p q n h a b := by
  have hU : Set.MapsTo (𝟙 X) (f₁ ⁻¹' A₁') ((f₁ ≫ g₁) ⁻¹' A₁) := fun _ hx ↦ hg₁ hx
  have hV : Set.MapsTo (𝟙 X) (f₂ ⁻¹' A₂') ((f₂ ≫ g₂) ⁻¹' A₂) := fun _ hx ↦ hg₂ hx
  have hf₁ : TopPair.ofSubsetMap f₁ (Set.mapsTo_preimage _ A₁') ≫ TopPair.ofSubsetMap g₁ hg₁ =
      TopPair.ofSubsetMap (𝟙 X) hU ≫ TopPair.ofSubsetMap (f₁ ≫ g₁) (Set.mapsTo_preimage _ _) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp)
  have hf₂ : TopPair.ofSubsetMap f₂ (Set.mapsTo_preimage _ A₂') ≫ TopPair.ofSubsetMap g₂ hg₂ =
      TopPair.ofSubsetMap (𝟙 X) hV ≫ TopPair.ofSubsetMap (f₂ ≫ g₂) (Set.mapsTo_preimage _ _) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by simp)
  rw [singularRelativeCupPullback_apply, singularRelativeCupPullback_apply,
    ← TopPair.singularCohomologyMap_comp_apply, ← TopPair.singularCohomologyMap_comp_apply, hf₁,
    hf₂, TopPair.singularCohomologyMap_comp_apply, TopPair.singularCohomologyMap_comp_apply,
    singularRelativeCup_naturality k u μ
      ((hA₁'.preimage f₁.hom.continuous).preimage continuous_subtypeVal)
      ((hA₂'.preimage f₂.hom.continuous).preimage continuous_subtypeVal)
      ((hA₁.preimage (f₁ ≫ g₁).hom.continuous).preimage continuous_subtypeVal)
      ((hA₂.preimage (f₂ ≫ g₂).hom.continuous).preimage continuous_subtypeVal) (𝟙 X) hU hV,
    ← TopPair.singularCohomologyMap_comp_apply]
  congr 3
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)

/-- **Compatibility with the absolute cup product**: the image in `Hⁿ(X)` of the relative cup
product of pulled-back classes of `a` and `b` is the cup product of the pull-backs along `f₁` and
`f₂` of the images of `a` and `b` in absolute cohomology. -/
@[simp]
lemma singularCohomologyπ_singularRelativeCupPullback (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂) {A₁ : Set Y₁} {A₂ : Set Y₂} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂)
    {Z : Set X} (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A₁).singularCohomology R k M p)
    (b : (TopPair.ofSubset A₂).singularCohomology S k N q) :
    (TopPair.ofSubset Z).singularCohomologyπ T k L n
        (singularRelativeCupPullback k u μ f₁ f₂ hA₁ hA₂ hZ p q n h a b) =
      X.singularCup k u μ p q n h
        (TopCat.singularCohomologyMap f₁ p ((TopPair.ofSubset A₁).singularCohomologyπ R k M p a))
        (TopCat.singularCohomologyMap f₂ q
          ((TopPair.ofSubset A₂).singularCohomologyπ S k N q b)) := by
  rw [singularRelativeCupPullback_apply,
    TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap,
    singularCohomologyπ_singularRelativeCup,
    TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap,
    TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap, TopCat.singularCohomologyMap_id]
  rfl

end Pullback

section Kronecker

variable {K : Type w} [CommRing K]

/-- **The Kronecker pairing of a relative cup product of pullbacks with a cross product.** Let
`u : T ⟶ R ⊗ S` be a diagonal of the chain coefficients and `μ : M ⊗ N ⟶ L` a pairing of the
cochain values, in modules over a commutative ring `K`, linear over any ring `k`. For open `A ⊆ X`
and `B ⊆ Y`, classes `a ∈ Hᵖ(X, A; R, M)` and `b ∈ H^q(Y, B; S, N)`, absolute classes
`x ∈ Hₚ(X; R)` and `y ∈ H_q(Y; S)`, and a class `c ∈ Hₙ(X × Y; T)` which `u` carries to the
homology cross product `x × y`, the relative cup product `pr₁^* a ⌣ pr₂^* b` along `u` and `μ`,
restricted to `(X × Y, Z)` for `Z ⊆ A × Y ∪ X × B`, evaluates on the image of `c` in
`Hₙ(X × Y, Z; T)` to `μ (⟨a, x⟩ ⊗ ⟨b, y⟩)`, where `x` and `y` are read in `Hₚ(X, A; R)` and
`H_q(Y, B; S)`. -/
theorem singularKronecker_singularRelativeCupPullback_fst_snd_of_map_eq_singularHomologyCross
    {k : Type*} [CommRing k] [Linear k (ModuleCat.{w} K)] [MonoidalLinear k (ModuleCat.{w} K)]
    (X Y : TopCat.{w}) {A : Set X} {B : Set Y} (hA : IsOpen A) (hB : IsOpen B) {Z : Set ↑(X ⊗ Y)}
    (hZ : Z ⊆ fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) {R S T M N L : ModuleCat.{w} K} (u : T ⟶ R ⊗ S)
    (μ : M ⊗ N ⟶ L) {p q n : ℕ} (h : p + q = n)
    (a : (TopPair.ofSubset A).singularCohomology R k M p)
    (b : (TopPair.ofSubset B).singularCohomology S k N q)
    (x : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) p).obj R).obj X)
    (y : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) q).obj S).obj Y)
    (c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) n).obj T).obj (X ⊗ Y))
    (hc : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) n).map u).app (X ⊗ Y) c =
      singularHomologyCross X Y R S p q n h (x ⊗ₜ y)) :
    (TopPair.ofSubset Z).singularKronecker k n
        (singularRelativeCupPullback k u μ (fst X Y) (snd X Y) hA hB hZ p q n h a b)
        ((TopPair.ofSubset Z).singularHomologyπ T n c) =
      μ ((TopPair.ofSubset A).singularKronecker k p a
          ((TopPair.ofSubset A).singularHomologyπ R p x) ⊗ₜ
        (TopPair.ofSubset B).singularKronecker k q b
          ((TopPair.ofSubset B).singularHomologyπ S q y)) := by
  -- Evaluating on the image of an absolute class is evaluating the image in absolute cohomology,
  -- where the relative cup product becomes the cup product of the pull-backs along the projections.
  refine (TopPair.singularKronecker_singularCohomologyπ_apply _ k n _ _).symm.trans ?_
  rw [singularCohomologyπ_singularRelativeCupPullback]
  exact (singularKronecker_singularCup_fst_snd_of_map_eq_singularHomologyCross X Y u μ h _ _ x y c
    hc).trans (congrArg μ.hom (congrArg₂ (· ⊗ₜ ·)
      (TopPair.singularKronecker_singularCohomologyπ_apply _ k p a x)
      (TopPair.singularKronecker_singularCohomologyπ_apply _ k q b y)))

end Kronecker

end TopCat

namespace TauCeti

/-! ### The relative cross product -/

variable (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]

end TauCeti
