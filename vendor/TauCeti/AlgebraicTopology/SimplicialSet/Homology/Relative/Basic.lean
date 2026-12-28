/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/SimplicialSet/Homology/Relative/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import TauCeti.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Algebra.Algebra.Hom

/-!
# Naturality in relative simplicial homology

For a pair of simplicial sets `P`, given by a monomorphism `X ⟶ Y`, Mathlib constructs the short
exact sequence of chain complexes `0 ⟶ C(X) ⟶ C(Y) ⟶ C(Y, X) ⟶ 0` and the connecting morphism
`Hₙ(Y, X) ⟶ Hₘ(X)` for `m + 1 = n`.  This file shows that a morphism of pairs induces a morphism
of these short exact sequences, and deduces that the connecting morphism is natural, so that it
forms a natural transformation `SSetPair.homologyδNatTrans`.

It also records that the quotient maps from ambient to relative chains and homology are natural in
the pair: they commute with morphisms of simplicial-set pairs. The short exact sequence of chain
complexes of a pair is split in each degree, because the map `C(X) ⟶ C(Y)` is induced by the
injection of the `n`-simplices of `X` into those of `Y` (`SSetPair.chainComplexXSplitting`); so
the relative chains are a retract of the ambient chains (`SSetPair.chainComplexXRetract`), and are
projective when those are (`SSetPair.projective_chainComplex_X`). The splitting computes the
connecting morphism on a relative cycle: lift it by the section, take the boundary and retract it
onto the chains of `X` (`SSetPair.homologyπ_homologyδ`). A morphism of pairs which is a
quasi-isomorphism on subcomplexes and ambient simplicial sets is a quasi-isomorphism on relative
chains (`SSetPair.quasiIso_chainComplexMap`), hence induces isomorphisms on relative homology.
Multiplication by a natural number invertible on the coefficients is invertible on relative chains
(`SSetPair.isIso_smul_id_chainComplex`), as it is on the chains of `X` and of `Y`.
The quotient maps on homology, the maps induced by morphisms of pairs and the connecting morphism
on homology are also natural in the coefficient object (`SSetPair.homologyπ_coefficient_naturality`,
`SSetPair.homologyMap_coefficient_naturality`, `SSetPair.homologyδ_coefficient_naturality`), the
last through the morphism of short exact sequences of chain complexes induced by a morphism of
coefficients (`SSetPair.chainComplexShortComplexCoefficientMap`), and the relative chains are
additive in the coefficient object (the `Functor.Additive` instance on
`SSetPair.chainComplexFunctor`).

The source is Eilenberg--Steenrod, *Foundations of Algebraic Topology*, Chapters I--III.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial

universe w

namespace SSetPair

variable {C : Type*} [Category* C] [HasCoproducts.{w} C] [Preadditive C]

/-- The morphism of chain complex sequences `C(X) ⟶ C(Y) ⟶ C(Y, X)` induced by a morphism of
pairs of simplicial sets. -/
noncomputable def chainComplexShortComplexMap {P P' : SSetPair.{w}} (f : P ⟶ P') (R : C) :
    P.chainComplexShortComplex R ⟶ P'.chainComplexShortComplex R where
  τ₁ := SSet.chainComplexMap f.left R
  τ₂ := SSet.chainComplexMap f.right R
  τ₃ := chainComplexMap f R
  comm₁₂ := ((chainComplexFunctorLeftToRight C).app R).naturality f
  comm₂₃ := ((chainComplexFunctorπ C).app R).naturality f

@[simp]
lemma chainComplexShortComplexMap_τ₁ {P P' : SSetPair.{w}} (f : P ⟶ P') (R : C) :
    (chainComplexShortComplexMap f R).τ₁ = SSet.chainComplexMap f.left R := by
  rw [chainComplexShortComplexMap.eq_def]

@[simp]
lemma chainComplexShortComplexMap_τ₂ {P P' : SSetPair.{w}} (f : P ⟶ P') (R : C) :
    (chainComplexShortComplexMap f R).τ₂ = SSet.chainComplexMap f.right R := by
  rw [chainComplexShortComplexMap.eq_def]

@[simp]
lemma chainComplexShortComplexMap_τ₃ {P P' : SSetPair.{w}} (f : P ⟶ P') (R : C) :
    (chainComplexShortComplexMap f R).τ₃ = chainComplexMap f R := by
  rw [chainComplexShortComplexMap.eq_def]

section CoefficientNaturality

variable {R R' : C} (φ : R ⟶ R') (P : SSetPair.{w})

/-- The morphism of short exact sequences `0 ⟶ C(X) ⟶ C(Y) ⟶ C(Y, X) ⟶ 0` of chain complexes of a
pair of simplicial sets induced by a morphism of coefficients. -/
def chainComplexShortComplexCoefficientMap :
    P.chainComplexShortComplex R ⟶ P.chainComplexShortComplex R' where
  τ₁ := ((SSet.chainComplexFunctor C).map φ).app P.left
  τ₂ := ((SSet.chainComplexFunctor C).map φ).app P.right
  τ₃ := ((chainComplexFunctor C).map φ).app P
  comm₁₂ := (((SSet.chainComplexFunctor C).map φ).naturality P.hom).symm
  comm₂₃ := congrArg (fun η ↦ η.app P) ((chainComplexFunctorπ C).naturality φ)

end CoefficientNaturality

/-- The chain maps induced by a morphism of pairs on the chains of the subobjects and of the ambient
simplicial sets commute with the inclusions of subobject chains into ambient chains. -/
@[reassoc]
lemma chainComplexMap_left_comp_chainComplexMap_hom (R : C) {P P' : SSetPair.{w}} (f : P ⟶ P') :
    SSet.chainComplexMap f.left R ≫ SSet.chainComplexMap P'.hom R =
      SSet.chainComplexMap P.hom R ≫ SSet.chainComplexMap f.right R :=
  ((chainComplexFunctorLeftToRight C).app R).naturality f

/-- The quotient maps from ambient to relative chains commute with the chain maps induced by a
morphism of pairs. -/
@[reassoc]
lemma chainComplexπ_naturality (R : C) {P P' : SSetPair.{w}} (f : P ⟶ P') :
    SSet.chainComplexMap f.right R ≫ P'.chainComplexπ R =
      P.chainComplexπ R ≫ SSetPair.chainComplexMap f R :=
  ((chainComplexFunctorπ C).app R).naturality f

/-- In each degree, the map from the chains of the subobject of a pair of simplicial sets to the
chains of the ambient simplicial set is a split monomorphism. -/
-- The term has type `IsSplitMono (Sigma.map' (P.hom.app (op ⦋n⦌)) fun _ ↦ 𝟙 R)`, so it uses the
-- definitional unfolding of `(sigmaConst.obj R).map` through which the degree-`n` component of
-- `SSet.chainComplexMap` reindexes a coproduct of copies of `R`.
instance (R : C) (P : SSetPair.{w}) (n : ℕ) : IsSplitMono ((SSet.chainComplexMap P.hom R).f n) :=
  TauCeti.isSplitMono_sigmaMap' (fun _ ↦ R) (P.hom.app (op ⦋n⦌))
    ((mono_iff_injective _).1 inferInstance)

variable {A : Type*} [Category* A] [HasCoproducts.{w} A] [Abelian A]

/-- The degree-`n` part `0 ⟶ Cₙ(X; R) ⟶ Cₙ(Y; R) ⟶ Cₙ(Y, X; R) ⟶ 0` of the short exact sequence
of chain complexes of a pair `X ⟶ Y` of simplicial sets is split: it is exact since the relative
chains are the cokernel of the ambient chains, and its first map is a split monomorphism. -/
noncomputable def chainComplexXSplitting (R : A) (P : SSetPair.{w}) (n : ℕ) :
    (ShortComplex.mk _ _ (P.chainComplex_condition_f R n)).Splitting :=
  ShortComplex.Splitting.ofExactOfRetraction _
    (ShortComplex.exact_of_g_is_cokernel _ (P.isColimitCokernelCoforkChainComplexX R n))
    (retraction ((SSet.chainComplexMap P.hom R).f n)) (IsSplitMono.id _) inferInstance

/-- The relative chains `Cₙ(Y, X; R)` of a pair `X ⟶ Y` of simplicial sets are a retract of the
ambient chains `Cₙ(Y; R)`: the degree-`n` sequence `0 ⟶ Cₙ(X) ⟶ Cₙ(Y) ⟶ Cₙ(Y, X) ⟶ 0` is split
(`SSetPair.chainComplexXSplitting`), so the quotient map to the relative chains has a section. -/
noncomputable def chainComplexXRetract (R : A) (P : SSetPair.{w}) (n : ℕ) :
    Retract ((P.chainComplex R).X n) ((P.right.chainComplex R).X n) :=
  ⟨(chainComplexXSplitting R P n).s, (P.chainComplexπ R).f n, (chainComplexXSplitting R P n).s_g⟩

/-- The relative chains `Cₙ(Y, X; R)` of a pair of simplicial sets are projective whenever the
ambient chains `Cₙ(Y; R)` are, for instance for chains with coefficients in a projective module. -/
instance projective_chainComplex_X (R : A) (P : SSetPair.{w}) (n : ℕ)
    [Projective ((P.right.chainComplex R).X n)] : Projective ((P.chainComplex R).X n) :=
  (chainComplexXRetract R P n).projective

/-- The connecting morphism of the long exact sequence of a pair of simplicial sets is natural:
for a morphism of pairs `f : P ⟶ P'`, the square formed by the connecting morphisms
`Hₙ(P) ⟶ Hₘ(P.left)` and `Hₙ(P') ⟶ Hₘ(P'.left)` and the maps induced by `f` commutes. -/
@[reassoc]
lemma homologyδ_naturality {P P' : SSetPair.{w}} (f : P ⟶ P') (R : A) (n m : ℕ)
    (h : m + 1 = n := by lia) :
    P.homologyδ R n m h ≫ SSet.homologyMap f.left R m =
      SSetPair.homologyMap f R n ≫ P'.homologyδ R n m h :=
  HomologicalComplex.HomologySequence.δ_naturality (chainComplexShortComplexMap f R)
    (P.shortExact_chainComplexShortComplex R) (P'.shortExact_chainComplexShortComplex R) n m
    (by simpa)

section CoefficientNaturality

variable {R R' : A} (φ : R ⟶ R') (P : SSetPair.{w})

/-- **The connecting morphism of a pair of simplicial sets is natural in the coefficients.** -/
@[reassoc]
lemma homologyδ_coefficient_naturality (n m : ℕ) (h : m + 1 = n) :
    P.homologyδ R n m h ≫
        HomologicalComplex.homologyMap (((SSet.chainComplexFunctor A).map φ).app P.left) m =
      HomologicalComplex.homologyMap (((chainComplexFunctor A).map φ).app P) n ≫
        P.homologyδ R' n m h :=
  HomologicalComplex.HomologySequence.δ_naturality
    (chainComplexShortComplexCoefficientMap (φ := φ) (P := P)) _ _ n m h

end CoefficientNaturality

/-- A morphism of pairs of simplicial sets which is a quasi-isomorphism on the subcomplexes and
on the ambient simplicial sets is a quasi-isomorphism on relative chains. -/
lemma quasiIso_chainComplexMap {P P' : SSetPair.{w}} (f : P ⟶ P') (R : A)
    [QuasiIso (SSet.chainComplexMap f.left R)] [QuasiIso (SSet.chainComplexMap f.right R)] :
    QuasiIso (SSetPair.chainComplexMap f R) := by
  have := HomologicalComplex.HomologySequence.quasiIso_τ₃ (chainComplexShortComplexMap f R)
    (P.shortExact_chainComplexShortComplex R) (P'.shortExact_chainComplexShortComplex R)
    (by rw [chainComplexShortComplexMap_τ₁]; infer_instance)
    (by rw [chainComplexShortComplexMap_τ₂]; infer_instance)
  rwa [chainComplexShortComplexMap_τ₃] at this

/-- A morphism of pairs of simplicial sets which is a quasi-isomorphism on the subcomplexes and
on the ambient simplicial sets induces isomorphisms on relative homology. -/
lemma isIso_homologyMap_of_quasiIso {P P' : SSetPair.{w}} (f : P ⟶ P') (R : A)
    [QuasiIso (SSet.chainComplexMap f.left R)] [QuasiIso (SSet.chainComplexMap f.right R)]
    (n : ℕ) : IsIso (SSetPair.homologyMap f R n) := by
  have := quasiIso_chainComplexMap f R
  infer_instance

variable {D : Type*} [Category* D] [HasCoproducts.{w} D] [Preadditive D]
  [CategoryWithHomology D]

/-- The quotient maps from ambient to relative simplicial homology are natural in the pair. -/
@[reassoc (attr := simp)]
lemma homologyπ_naturality {P P' : SSetPair.{w}} (f : P ⟶ P') (R : D) (n : ℕ) :
    SSet.homologyMap f.right R n ≫ P'.homologyπ R n =
      P.homologyπ R n ≫ SSetPair.homologyMap f R n := by
  have h : SSet.chainComplexMap f.right R ≫ P'.chainComplexπ R =
      P.chainComplexπ R ≫ SSetPair.chainComplexMap f R :=
    ((chainComplexFunctorπ D).app R).naturality f
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, h]

/-- The quotient maps from ambient to relative simplicial homology are natural in the coefficient
object. -/
@[reassoc]
lemma homologyπ_coefficient_naturality (P : SSetPair.{w}) {R R' : D} (φ : R ⟶ R') (n : ℕ) :
    HomologicalComplex.homologyMap (((SSet.chainComplexFunctor D).map φ).app P.right) n ≫
        P.homologyπ R' n =
      P.homologyπ R n ≫
        HomologicalComplex.homologyMap (((chainComplexFunctor D).map φ).app P) n := by
  have h : ((SSet.chainComplexFunctor D).map φ).app P.right ≫ P.chainComplexπ R' =
      P.chainComplexπ R ≫ ((chainComplexFunctor D).map φ).app P :=
    congrArg (fun η ↦ η.app P) ((chainComplexFunctorπ D).naturality φ)
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, h]

end SSetPair
