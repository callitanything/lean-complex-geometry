/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Geometry.Convex.ConvexSpace.Topology

/-!
# Singular chain complexes

Facet restriction is `ContinuousMap.simplexFace`, composition with the facet inclusion
`Convexity.StdSimplex.faceInclusion`, which is the map of the coface map `SimplexCategory.δ`
(`Convexity.StdSimplex.map_δ_eq_faceInclusion`); `TopCat.toSSetObjEquiv_symm_δ` identifies it with
the actual simplicial face.

This module relates the singular-chain functor to the chain map induced by a map of singular
simplicial sets, and the singular homology functor to the simplicial homology of the singular
simplicial set and the map it induces, also applied to a class
(`TauCeti.singularHomologyFunctor_obj_map_hom_apply`), and likewise for a change of coefficients
(`TauCeti.singularHomologyFunctor_map_app_hom_apply`). It also exposes additivity of the
coefficient homology functor, inherited from the singular-chain and homology functors.
It records restriction along subspace inclusions (`TopCat.chainComplexMap_f_comp_subtypeVal`)
without requiring the small-chain subdivision theory.
It also records the degree-zero component of Mathlib's identification of the singular chains of
a totally disconnected space with an alternating constant complex
(`TauCeti.ιChainComplex_singularChainComplexFunctorIsoOfTotallyDisconnectedSpace_hom_f_zero`),
and the vanishing of the singular homology of the empty space
(`TauCeti.isZero_singularHomology_of_isEmpty`), so that a space with nonzero singular homology is
nonempty (`TauCeti.nonempty_of_not_isZero_singularHomology`).
Applied to a class, the homology map induced by a composite of continuous maps is the composite of
the homology maps (`ContinuousMap.homologyMap_comp_apply`).
A commuting square of continuous maps gives a commuting square of homology maps
(`TauCeti.homologyMap_toSSet_ofHom_comp_comm`). With coefficients in a module, coefficient
morphisms commute with the maps induced by continuous maps
(`TauCeti.homologyMap_chainComplexFunctor_map_apply`).
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped Simplicial

universe w v u

namespace ContinuousMap

open Convexity

end ContinuousMap

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (R : C)

/-- The singular chain complex functor with coefficients in `R` sends a continuous map `f` to the
simplicial chain map induced by the singular simplicial map `TopCat.toSSet.map f`. -/
@[simp]
lemma singularChainComplexFunctor_obj_map {X Y : TopCat.{w}} (f : X ⟶ Y) :
    ((AlgebraicTopology.singularChainComplexFunctor C).obj R).map f =
      SSet.chainComplexMap (TopCat.toSSet.map f) R := rfl

/-- The singular homology functor with coefficients in `R` evaluates on a space `X` to the
simplicial homology of its singular simplicial set `TopCat.toSSet.obj X`. -/
lemma singularHomologyFunctor_obj_obj_eq_toSSet_homology [CategoryWithHomology C] (n : ℕ)
    (X : TopCat.{w}) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj X =
      (TopCat.toSSet.obj X).homology R n := rfl

/-- The singular homology functor with coefficients in `R` sends a continuous map `f` to the
simplicial homology map induced by the singular simplicial map `TopCat.toSSet.map f`. -/
lemma singularHomologyFunctor_obj_map [CategoryWithHomology C] (n : ℕ) {X Y : TopCat.{w}}
    (f : X ⟶ Y) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map f =
      SSet.homologyMap (TopCat.toSSet.map f) R n := rfl

/-- A coefficient morphism acts on singular homology by the map in homology of its simplicial chain
map evaluated at the singular simplicial set. -/
lemma singularHomologyFunctor_map_app [CategoryWithHomology C] {R R' : C} (g : R ⟶ R') (n : ℕ)
    (X : TopCat.{w}) :
    ((AlgebraicTopology.singularHomologyFunctor C n).map g).app X =
      HomologicalComplex.homologyMap
        (((SSet.chainComplexFunctor C).map g).app (TopCat.toSSet.obj X)) n :=
  (rfl)

/-- The map of the singular homology functor applied to a class `μ` typed in `SSet.homology` of
the singular simplicial set, rewritten as the simplicial homology map. The left side applies a
map out of the homology functor's object to `μ`, which agrees with `SSet.homology` only after
unfolding; the right side is well typed as stated, so later rewrites can match it syntactically. -/
theorem singularHomologyFunctor_obj_map_hom_apply {Λ : Type*} [Ring Λ] (L : ModuleCat.{w} Λ)
    {X Y : TopCat.{w}} (f : X ⟶ Y) {k : ℕ}
    (μ : ((TopCat.toSSet.obj X).homology L k : ModuleCat.{w} Λ)) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj L).map f).hom μ =
      (SSet.homologyMap (TopCat.toSSet.map f) L k).hom μ :=
  (rfl)

/-- **The singular homology of the empty space vanishes** in every degree, for arbitrary
coefficients: there are no singular simplices, so the singular chain complex is zero. -/
theorem isZero_singularHomology_of_isEmpty [CategoryWithHomology C] (X : TopCat.{w}) [IsEmpty X]
    (n : ℕ) : IsZero (((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj X) := by
  have : (TopCat.toSSet.obj X).HasDimensionLT 0 :=
    (SSet.notNonempty_iff_hasDimensionLT_zero _).mp fun ⟨σ⟩ ↦
      isEmptyElim (TopCat.toSSetObj₀Equiv σ)
  exact (HomologicalComplex.homologyFunctor _ _ n).map_isZero
    ((TopCat.toSSet.obj X).isZero_chainComplex R)

section ModuleCat

end ModuleCat

end TauCeti

namespace ContinuousMap

variable {X Y Z : Type w} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

end ContinuousMap

namespace Convexity.StdSimplex

end Convexity.StdSimplex

namespace TopCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  {R : C} {X : TopCat.{w}}

end TopCat

namespace AlgebraicTopology

variable (C : Type u) [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C]

end AlgebraicTopology
