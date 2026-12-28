/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/Cubical/Kunneth.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.CrossProduct
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.HomologyCross
public import Mathlib.Algebra.Homology.Double
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.Algebra.Homology.HomologicalComplex.Projective.Dimension

/-!
# The cubical Eilenberg–Zilber theorem and the Künneth theorem for cubical homology

The cubical cross product `TauCeti.cubicalCrossProduct`, `N(X; k) ⊗ N(Y; k) ⟶ N(X × Y; k)`, is a
quasi-isomorphism (`TauCeti.quasiIso_cubicalCrossProduct`).  After the comparison with simplicial
chains it is naturally chain homotopic to the tensor product of the two comparison maps followed
by the simplicial cross product (`TauCeti.cubicalSingularCrossProductHomotopy`), which is a
quasi-isomorphism since the shuffle map is a homotopy equivalence (Eilenberg–Zilber) and the
comparison maps are homotopy equivalences.

The Künneth map of the cubical chain complexes, `⨁_{p + q = n} Hₚ(X; k) ⊗ H_q(Y; k) ⟶ Hₙ(X × Y; k)`
with the cubical homology modules, is the algebraic Künneth map followed by the map induced by the
cross product (`TauCeti.cubicalHomologyKunneth`).  The Künneth theorem for it is the algebraic
Künneth theorem for the chain complexes `N(X; k)` and `N(Y; k)`, transported along the cross
product: when the cycles split off and the homology splits off the cycles, for instance over a
semisimple ring, it is an isomorphism, and over a principal ideal domain the Künneth sequence is
exact.  The normalized cubical chains are projective, being a retract of the free module on the
cubes (an instance in `Cubical/Normalization.lean`).

## Main definitions and results

* `TauCeti.quasiIso_cubicalCrossProduct`: the cubical cross product is a quasi-isomorphism.
* `TauCeti.cubicalHomologyKunneth`: the Künneth map of cubical homology.
* `TauCeti.isIso_cubicalHomologyKunneth`: the Künneth theorem for cubical homology.
* `TauCeti.cubicalHomologyKunnethShortComplex_shortExact`: the Künneth sequence over a principal
  ideal domain.
* `TauCeti.tensorHom_comp_singularHomologyKunneth`: the cubical Künneth map corresponds to the
  singular Künneth map (`TopCat.singularHomologyKunneth`) under the comparison isomorphism.
* `TauCeti.singularCubicalHomologyIso_inv_homologyMap_cubicalCrossProduct_homologyCross`: on
  classes, the comparison isomorphism carries the cubical cross product to the singular one
  (`TopCat.singularHomologyCrossBilinear`).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex Limits
open scoped TensorProduct

universe u

namespace TauCeti

variable (k : Type u) [CommRing k]

variable (X Y : TopCat.{u})

/-- **The Künneth map of cubical homology**,
`⨁_{p + q = n} Hₚ(X; k) ⊗ H_q(Y; k) ⟶ Hₙ(X × Y; k)`, with the homology of the normalized cubical
chains: the algebraic Künneth map of the chain complexes `N(X; k)` and `N(Y; k)` followed by the
map induced by the cubical cross product. -/
def cubicalHomologyKunneth (n : ℕ) :
    GradedObject.Monoidal.tensorObj
        (fun p ↦ ((normalizedCubicalChainComplex k).obj X).homology p)
        (fun q ↦ ((normalizedCubicalChainComplex k).obj Y).homology q) n ⟶
      ((normalizedCubicalChainComplex k).obj (X ⊗ Y)).homology n :=
  homologyKunneth ((normalizedCubicalChainComplex k).obj X)
      ((normalizedCubicalChainComplex k).obj Y) n ≫
    homologyMap (cubicalCrossProduct k X Y) n

/-- The cubical Künneth map is the algebraic Künneth map of the chain complexes followed by the
map induced by the cubical cross product. -/
theorem cubicalHomologyKunneth_def (n : ℕ) :
    cubicalHomologyKunneth k X Y n =
      homologyKunneth ((normalizedCubicalChainComplex k).obj X)
          ((normalizedCubicalChainComplex k).obj Y) n ≫
        homologyMap (cubicalCrossProduct k X Y) n :=
  (rfl)

/-- The cubical Künneth map restricts to the homology cross product followed by the map induced by
the cubical cross product on each summand. -/
@[reassoc (attr := simp)]
theorem ι_cubicalHomologyKunneth (p q n : ℕ) (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj
        (fun p ↦ ((normalizedCubicalChainComplex k).obj X).homology p)
        (fun q ↦ ((normalizedCubicalChainComplex k).obj Y).homology q) p q n h ≫
      cubicalHomologyKunneth k X Y n =
      homologyCross ((normalizedCubicalChainComplex k).obj X)
          ((normalizedCubicalChainComplex k).obj Y) p q n h ≫
        homologyMap (cubicalCrossProduct k X Y) n := by
  rw [cubicalHomologyKunneth_def, ← Category.assoc, ι_homologyKunneth]

/-- **The cubical Künneth map is the simplicial one under the comparison**: the tensor product of
the comparison isomorphisms on homology, followed by the algebraic Künneth map of the singular
chain complexes and the map induced by the simplicial cross product, is the cubical Künneth map
followed by the comparison isomorphism of the product.  Equivalently, the cubical cross product
corresponds to the homology cross product of singular homology. -/
theorem tensorHom_comp_homologyKunneth_comp_homologyMap_singularCrossProduct (n : ℕ) :
    GradedObject.Monoidal.tensorHom (fun p ↦ homologyMap ((cubicalToSingular k).app X) p)
        (fun q ↦ homologyMap ((cubicalToSingular k).app Y) q) n ≫
      homologyKunneth ((singularChains k).obj X) ((singularChains k).obj Y) n ≫
        homologyMap (singularCrossProduct k X Y) n =
      cubicalHomologyKunneth k X Y n ≫ homologyMap ((cubicalToSingular k).app (X ⊗ Y)) n := by
  rw [← Category.assoc, homologyKunneth_naturality, Category.assoc, ← homologyMap_comp,
    cubicalHomologyKunneth_def, Category.assoc, ← homologyMap_comp,
    ← cubicalCrossProductToSingularApp_def,
    homologyMap_cubicalCrossProductToSingularApp_eq_singularCrossProductOfCubicalApp,
    singularCrossProductOfCubicalApp_def, HomologicalComplex.tensorHom_eq_mapBifunctorMap]

/-- The same statement for the Künneth map of singular homology with coefficients in the ring
(`TopCat.singularHomologyKunneth`, followed by the unitor `k ⊗ k ≅ k`). -/
theorem tensorHom_comp_singularHomologyKunneth (n : ℕ) :
    GradedObject.Monoidal.tensorHom (fun p ↦ homologyMap ((cubicalToSingular k).app X) p)
        (fun q ↦ homologyMap ((cubicalToSingular k).app Y) q) n ≫
      (TopCat.singularHomologyKunneth X Y (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)) n ≫
        ((AlgebraicTopology.singularHomologyFunctor _ n).map
          (λ_ (𝟙_ (ModuleCat.{u} k))).hom).app (X ⊗ Y)) =
      cubicalHomologyKunneth k X Y n ≫ homologyMap ((cubicalToSingular k).app (X ⊗ Y)) n := by
  have h := tensorHom_comp_homologyKunneth_comp_homologyMap_singularCrossProduct k X Y n
  have e := homologyMap_comp (TopCat.shuffle X Y (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)))
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} k)).map
      (λ_ (𝟙_ (ModuleCat.{u} k))).hom).app (X ⊗ Y)) n
  have h2 : homologyMap (singularCrossProduct k X Y) n =
      homologyMap (TopCat.shuffle X Y (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))) n ≫
        homologyMap (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} k)).map
          (λ_ (𝟙_ (ModuleCat.{u} k))).hom).app (X ⊗ Y)) n := by
    rw [singularCrossProduct_def]
    exact e
  rw [h2] at h
  rw [TopCat.singularHomologyKunneth_def]
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans h

/-- **The comparison carries the cubical cross product to the singular cross product**: for
classes `a` of `X` and `b` of `Y` in normalized cubical homology, the class of the cubical cross
product `a × b` is sent by the comparison isomorphism to the singular cross product, with the
coefficients `k ⊗ k` identified with `k`, of the classes of `a` and `b`. This is the restriction of
`TauCeti.tensorHom_comp_singularHomologyKunneth` to the summand of bidegree `(p, q)`. -/
theorem singularCubicalHomologyIso_inv_homologyMap_cubicalCrossProduct_homologyCross
    (p q n : ℕ) (h : p + q = n)
    (a : ((normalizedCubicalChainComplex k).obj X).homology p)
    (b : ((normalizedCubicalChainComplex k).obj Y).homology q) :
    (singularCubicalHomologyIso k (X ⊗ Y) n).inv
        (homologyMap (cubicalCrossProduct k X Y) n
          (homologyCross ((normalizedCubicalChainComplex k).obj X)
            ((normalizedCubicalChainComplex k).obj Y) p q n h (a ⊗ₜ b))) =
      TopCat.singularHomologyCrossBilinear k X Y p q n h
        ((singularCubicalHomologyIso k X p).inv a) ((singularCubicalHomologyIso k Y q).inv b) := by
  have key : (homologyMap ((cubicalToSingular k).app X) p ⊗ₘ
        homologyMap ((cubicalToSingular k).app Y) q) ≫
        TopCat.singularHomologyCross X Y (𝟙_ (ModuleCat.{u} k)) (𝟙_ _) p q n h ≫
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).map
            (λ_ (𝟙_ _)).hom).app (X ⊗ Y) =
      (homologyCross ((normalizedCubicalChainComplex k).obj X)
          ((normalizedCubicalChainComplex k).obj Y) p q n h ≫
        homologyMap (cubicalCrossProduct k X Y) n) ≫
        homologyMap ((cubicalToSingular k).app (X ⊗ Y)) n := by
    have e := congrArg (GradedObject.Monoidal.ιTensorObj _ _ p q n h ≫ ·)
      (tensorHom_comp_singularHomologyKunneth k X Y n)
    rw [GradedObject.Monoidal.ι_tensorHom_assoc] at e
    rw [← TopCat.ι_singularHomologyKunneth X Y _ _ n p q h,
      ← ι_cubicalHomologyKunneth k X Y p q n h]
    simp only [Category.assoc] at e ⊢
    exact e
  have e' := congrArg (fun f ↦ f (a ⊗ₜ b)) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at e'
  rw [singularCubicalHomologyIso_inv, singularCubicalHomologyIso_inv,
    singularCubicalHomologyIso_inv, TopCat.singularHomologyCrossBilinear_apply]
  exact e'.symm

variable [NoZeroDivisors k] [IsPrincipalIdealRing k]

end TauCeti

end

end
