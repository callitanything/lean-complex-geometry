/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/SimplicialSet/Homology/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.DirectSum.Finsupp
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Module.Projective
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Simplicial chains with varying coefficients

This file records how the coproduct inclusion associated to a simplex behaves under the
simplicial operators and under a morphism of coefficient objects, and how the degreewise
components of the chain maps induced by maps of simplicial sets compose with each other and with
changes of coefficients. It also records that, for modules over a ring, simplicial chain modules
with semisimple coefficients are semisimple and, over a commutative ring, those with flat
coefficients are flat. Simplicial chains with projective coefficients are projective, both as
modules and, for coefficients in any preadditive category with coproducts, as objects of that
category.

For a module `V` over a ring `k`, the simplicial `n`-chains
`(X.chainComplex (ModuleCat.of k V)).X n` are the finitely supported functions from the
`n`-simplices of `X` to `V` (`SSet.chainsLinearEquivFinsupp`): a chain is a finite sum
`∑ vᵢ σᵢ` of simplices `σᵢ` with coefficients `vᵢ ∈ V`. Under this identification, the chain
maps induced by maps of simplicial sets push coefficient functions forward along the map on
simplices (`SSet.chainsLinearEquivFinsupp_chainComplexMap_f`), and changing the coefficients
along a linear map applies it to the coefficient functions
(`SSet.chainsLinearEquivFinsupp_chainComplexFunctor_map`).

## Implementation notes

The equivalence `SSet.chainsLinearEquivFinsupp` composes Mathlib's identification of a coproduct
in `ModuleCat` with a direct sum (`ModuleCat.coprodIsoDirectSum`) with the equivalence between
direct sums and finitely supported functions (`finsuppLEquivDirectSum`). The simplicial chain
complex and its description as a coproduct come from Mathlib's
`Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic` (Joël Riou and Andrew Yang).
-/

public section

noncomputable section

open CategoryTheory Limits

open scoped Simplicial

universe w v u

namespace SSet

section

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  {X : SSet.{w}} {R R' : C}

/-- Mapping the coefficient object of simplicial chains applies the coefficient morphism before
the coproduct inclusion associated to each simplex. -/
@[reassoc (attr := simp)]
lemma ιChainComplex_chainComplexFunctor_map_app_f (f : R ⟶ R') {n : ℕ} (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ (((chainComplexFunctor C).map f).app X).f n =
      f ≫ X.ιChainComplex x := by
  dsimp [chainComplexFunctor, ιChainComplex, chainComplex]
  simp

/-- The identity of a simplicial set induces the identity chain map. -/
lemma chainComplexMap_id (X : SSet.{w}) (R : C) : chainComplexMap (𝟙 X) R = 𝟙 _ :=
  CategoryTheory.Functor.map_id _ _

/-- The degreewise components of the chain maps induced by maps of simplicial sets compose like
the maps themselves. -/
@[reassoc]
lemma chainComplexMap_f_comp {X Y Z : SSet.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) (R : C) (n : ℕ) :
    (chainComplexMap f R).f n ≫ (chainComplexMap g R).f n =
      (chainComplexMap (f ≫ g) R).f n := by
  rw [← HomologicalComplex.comp_f, ← Functor.map_comp]

/-- The chain maps induced by maps of simplicial sets commute, degreewise, with changes of
coefficients. -/
@[reassoc]
lemma chainComplexMap_f_chainComplexFunctor_map_app_f {X Y : SSet.{w}} (f : X ⟶ Y)
    (u : R ⟶ R') (n : ℕ) :
    (chainComplexMap f R).f n ≫ (((chainComplexFunctor C).map u).app Y).f n =
      (((chainComplexFunctor C).map u).app X).f n ≫ (chainComplexMap f R').f n := by
  rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, NatTrans.naturality]

end

/-- The simplicial chain modules `Cₙ(X; M) = ⨁ M` with projective coefficients `M` are
projective. -/
instance projective_chainComplex_X {k : Type*} [Ring k] (X : SSet.{w})
    (M : ModuleCat.{w} k) [Module.Projective k M] (n : ℕ) :
    Module.Projective k ((X.chainComplex M).X n) := by
  classical
  -- `Cₙ(X; M)` is by definition the coproduct of copies of `M` indexed by the `n`-simplices.
  exact .of_equiv' (ModuleCat.coprodIsoDirectSum fun _ : X _⦋n⦌ ↦ M).toLinearEquiv.symm

/-- The simplicial chains `Cₙ(X; R) = ∐ R` with coefficients in a projective object `R` of a
preadditive category with coproducts are projective. -/
instance projective_chainComplex_X_of_projective {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] [Preadditive C] (X : SSet.{w}) (R : C) [Projective R] (n : ℕ) :
    Projective ((X.chainComplex R).X n) where
  factors f e _ := ⟨Cofan.IsColimit.desc (X.isColimitChainComplexXCofan R n)
      fun x ↦ Projective.factorThru (X.ιChainComplex x ≫ f) e,
    -- The injections of the cofan defining the chains are the summand inclusions
    -- `X.ιChainComplex x`, so `Cofan.IsColimit.fac` computes the lift on each summand.
    X.chainComplex_hom_ext fun x ↦
      (Cofan.IsColimit.fac_assoc _ _ x _).trans (Projective.factorThru_comp _ _)⟩

/-! ### Simplicial chains as finitely supported functions -/

section Chains

variable (X : SSet.{w}) {k : Type*} [Ring k]

variable {V W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {n : ℕ}

end Chains

end SSet
