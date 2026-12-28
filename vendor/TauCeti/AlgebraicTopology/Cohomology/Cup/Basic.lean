/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Cohomology/Cup/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Algebra.Homology.Monoidal.Cup
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Singular.AlexanderWhitney.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic

/-!
# The cup product in singular cohomology

Let `C` be a `k`-linear preadditive monoidal category with coproducts.  For a space `X`, the
cup product of singular cochains is the cup product of cochains
(`TauCeti.ChainComplex.cupCochain`) along the Alexander–Whitney diagonal
`X.alexanderWhitneyDiagonal u : C(X; T) ⟶ C(X; R) ⊗ C(X; S)` of a coefficient morphism
`u : T ⟶ R ⊗ S` (`TopCat.alexanderWhitneyDiagonal`), for a pairing `μ : M ⊗ N ⟶ P` of
coefficient objects: a cochain `φ` of degree `p` with values in `M` and a cochain `ψ` of degree
`q` with values in `N` give the cochain of degree `n = p + q` with values in `P` whose value on a
singular simplex `σ` is `μ (φ (σ|[0, …, p]) ⊗ ψ (σ|[p, …, n]))`, precomposed with `u`
(`TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal`).  It satisfies the Leibniz rule
`TauCeti.ChainComplex.d_comp_cupCochain`, and so, when `C` is moreover abelian, descends to the
`k`-bilinear cup product `TopCat.singularCup` on singular cohomology, which is natural in `X`.

For the cohomology of `X` with coefficients in modules over a commutative ring `k`, take
`C := ModuleCat k`, `R = S = T = 𝟙_ (ModuleCat k)` (the module `k`) and `u = (λ_ _).inv`; then
`φ ⌣ ψ` evaluates `σ` to `μ (φ (σ|[0, …, p]) ⊗ ψ (σ|[p, …, n]))`, the cup product of Hatcher,
Section 3.2.

The cup product is associative and unital.  Associativity relates cup products along four
diagonals and four pairings, and holds when the coefficient morphisms are coassociative and the
pairings associative up to the associators; both sides then evaluate a simplex on its front,
middle and back faces.  The unit is the class of the constant `0`-cocycle
`TopCat.constSingularCocycle` whose value is the unit of the pairing.

## Main definitions and results

* `TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal`: the cup product of singular
  cochains on a singular simplex, with
  `TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal` the product of values for
  coefficients in a commutative ring, and `TopCat.cochainValuesEquiv_cupCochain_one_one` its
  case of two `1`-cochains on a `2`-simplex.
* `TopCat.singularCup`: the cup product on singular cohomology, with `TopCat.singularCup_homologyπ`
  computing it on classes of cocycles and `TopCat.singularCup_naturality` its naturality.
* `TopCat.singularCup_eq_homologyMap_singularCup`: the cup product along a coefficient morphism
  `u` is the cup product along the identity followed by the coefficient change induced by `u`.
* `TopCat.singularCup_precomp`: compatibility of the cup product with the change of chain
  coefficients `TopCat.singularCohomologyChainCoefficientMap`, and
  `TopCat.singularCup_comp_tensorHom` its compatibility with the changes of chain coefficients of
  the two factors.
* `TopCat.singularCup_homologyMap_linearYonedaObjMap_left`,
  `TopCat.singularCup_homologyMap_linearYonedaObjMap_right` and
  `TopCat.homologyMap_linearYonedaObjMap_singularCup`: changing the cochain values of either factor,
  or of the product, is changing the pairing.
* `TopCat.cupCochain_alexanderWhitneyDiagonal_assoc` and `TopCat.singularCup_assoc`:
  associativity of the cup product of cochains and on cohomology, with
  `TopCat.singularCup_assoc_unit` the commutative-ring case and
  `TopCat.singularCup_assoc_tensorUnit` the form along the left unitor.
* `TopCat.cupCochain_constCochain_left`, `TopCat.cupCochain_constCochain_right`,
  `TopCat.singularCup_constSingularCocycle_left` and
  `TopCat.singularCup_constSingularCocycle_right`: the unit laws.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.2, including the associativity and unit of the cup product.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicTopology Simplicial
  HomologicalComplex

universe w v u

namespace TopCat

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

section Cochain

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {k : Type*} [CommSemiring k] [Linear k C] [MonoidalLinear k C]
  {R S T M N P : C}

section Laws

variable {R₁ R₂ R₃ T₁₂ T₂₃ M₁ M₂ M₃ M₁₂ M₂₃ : C}

end Laws

end Cochain

section Cohomology

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T M N P : C}

/-- **The cup product on singular cohomology**,
`Hᵖ(X; R, M) × H^q(X; S, N) ⟶ Hⁿ(X; T, P)` for `p + q = n`: the cup product of cohomology classes
along the Alexander–Whitney diagonal `X.alexanderWhitneyDiagonal u` and the pairing
`μ : M ⊗ N ⟶ P`, `k`-bilinear and natural in `X` (`TopCat.singularCup_naturality`). -/
def singularCup (X : TopCat.{w}) (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n) :
    X.singularCohomology R k M p →ₗ[k] X.singularCohomology S k N q →ₗ[k]
      X.singularCohomology T k P n :=
  TauCeti.ChainComplex.cup k (X.alexanderWhitneyDiagonal u) μ p q n h

/-- **Naturality of the cup product**: for a continuous map `f : X ⟶ Y`, pulling back two
cohomology classes of `Y` along `f` and cupping them is pulling back their cup product. -/
lemma singularCup_naturality {X Y : TopCat.{w}} (f : X ⟶ Y) (k : Type*) [CommRing k]
    [Linear k C] [MonoidalLinear k C] (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P)
    (p q n : ℕ) (h : p + q = n)
    (α : Y.singularCohomology R k M p) (β : Y.singularCohomology S k N q) :
    X.singularCup k u μ p q n h (TopCat.singularCohomologyMap f p α)
        (TopCat.singularCohomologyMap f q β) =
      TopCat.singularCohomologyMap f n (Y.singularCup k u μ p q n h α β) :=
  TauCeti.ChainComplex.cup_naturality _ μ _ _ _ _ (alexanderWhitneyDiagonal_naturality f u)
    p q n h α β

/-- The cup product along the coefficient morphism `f ≫ u` is the cup product along `u` followed
by the change of chain coefficients along `f`. -/
lemma singularCup_precomp (X : TopCat.{w}) (k : Type*) [CommRing k] [Linear k C]
    [MonoidalLinear k C] {R' : C} (f : R' ⟶ T) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) (p q n : ℕ)
    (h : p + q = n) (a : X.singularCohomology R k M p) (b : X.singularCohomology S k N q) :
    X.singularCup k (f ≫ u) μ p q n h a b =
      X.singularCohomologyChainCoefficientMap k P f n (X.singularCup k u μ p q n h a b) := by
  have hD : X.alexanderWhitneyDiagonal (f ≫ u) =
      ((SSet.chainComplexFunctor C).map f).app (toSSet.obj X) ≫ X.alexanderWhitneyDiagonal u := by
    simp only [TauCeti.alexanderWhitneyDiagonal_def, Functor.map_comp, NatTrans.comp_app,
      Category.assoc]
  rw [singularCup, singularCup, hD]
  exact TauCeti.ChainComplex.cup_precomp _ _ _ _ _ _ _ _ _

/-- Changing the cochain values of the first factor along `f : M ⟶ M'` and cupping along
`μ' : M' ⊗ N ⟶ P` is cupping along the pairing `(f ▷ N) ≫ μ'`. -/
lemma singularCup_homologyMap_linearYonedaObjMap_left (X : TopCat.{w}) (k : Type*) [CommRing k]
    [Linear k C] [MonoidalLinear k C] (u : T ⟶ R ⊗ S) {M' : C} (f : M ⟶ M') (μ' : M' ⊗ N ⟶ P)
    (p q n : ℕ) (h : p + q = n) (a : X.singularCohomology R k M p)
    (b : X.singularCohomology S k N q) :
    X.singularCup k u μ' p q n h
        (homologyMap (((toSSet.obj X).chainComplex R).linearYonedaObjMap k f) p a) b =
      X.singularCup k u ((f ▷ N) ≫ μ') p q n h a b := by
  rw [singularCup, singularCup]
  exact TauCeti.ChainComplex.cup_homologyMap_linearYonedaObjMap_left _ f μ' p q n h a b

section Laws

variable {R₁ R₂ R₃ T₁₂ T₂₃ M₁ M₂ M₃ M₁₂ M₂₃ : C}

end Laws

end Cohomology

end TopCat

namespace TauCeti

/-- The singular cup product is the cohomological product along the Alexander–Whitney diagonal. -/
lemma singularCup_def {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
    [MonoidalCategory C] [MonoidalPreadditive C] (k : Type*) [CommRing k] [Linear k C]
    [MonoidalLinear k C] {X : TopCat.{w}} {R S T M N P : C}
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ P) (p q n : ℕ) (h : p + q = n) :
    X.singularCup k u μ p q n h =
      ChainComplex.cup k (X.alexanderWhitneyDiagonal u) μ p q n h :=
  (rfl)

end TauCeti
