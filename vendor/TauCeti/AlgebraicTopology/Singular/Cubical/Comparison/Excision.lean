/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/Cubical/Comparison/Excision.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic

/-!
# The long exact sequence and excision for cubical singular chains

The short exact sequence `0 ⟶ N(A) ⟶ N(X) ⟶ N(X, A) ⟶ 0` of normalized cubical chains of a
topological pair gives the **long exact sequence of the pair** in cubical homology, with
connecting morphism `TopPair.cubicalHomologyδ`.  The comparison maps form a morphism of short
exact sequences from the simplicial one, so this connecting morphism corresponds to the singular
one under the comparison isomorphisms (`TopPair.singularCubicalHomologyIso_hom_cubicalHomologyδ`).

Conversely, a relative class `c ∈ Hₘ₊₁(X, A)` lifts to a normalized cubical chain of `X` with a
prescribed boundary: any cycle `z` of `A` representing the image of `c` under the connecting
morphism is the boundary of a chain of `X` which is a relative cycle representing `c`
(`TopPair.exists_boundary_eq_of_cubicalHomologyδ_eq`), and two such chains differ by a boundary
plus a cycle of `A` (`TopPair.exists_sub_eq_boundary_add_map`). The class `c` may equally be given
in relative singular homology (`TopPair.exists_boundary_eq_of_singularHomologyδ_eq`). Applied to
a compact oriented manifold `M` with boundary, with `c = [M, ∂M]` and `z` a fundamental cycle of
`∂M` (so that the connecting morphism sends `c` to the class of `z`), this gives a fundamental
chain of `M` relative to its boundary whose boundary is exactly `z`.

On a chain `s` of `X` representing a relative class, with boundary the image of an `n`-cycle `w`
of `A`, the connecting morphism takes the value `[w]`
(`TopPair.IsCubicalRepresentative.cubicalHomologyδ_eq`). The simplest relative cycles are single
cubes. A singular cube `c` of `X` sending the boundary of
the cube into `A` has its faces in `A`, and the signed sum of these faces is a cycle of `A`
(`TopPair.cubicalBoundaryCycleOfCube`) whose image in `X` is the boundary of `c`. The connecting
morphism sends the relative class of `c` to the class of this cycle
(`TopPair.cubicalHomologyδ_homologyπ_cubicalCycleOfCube`), and it is an isomorphism in positive
degrees when `X` is contractible (`TopPair.isIso_cubicalHomologyδ_of_contractibleSpace`).

**Excision** is transported from relative singular homology: a map of pairs inducing isomorphisms
on relative singular homology induces isomorphisms on relative cubical homology
(`TopPair.isIso_homologyMap_cubicalChainComplexMap_of_isIso`), which applies to the excision maps
of `TauCeti.AlgebraicTopology.Singular.Excision`.

## Main definitions

* `TopPair.cubicalHomologyδ`: the connecting morphism `Hₙ(X, A) ⟶ Hₘ(A)` of cubical homology.

## Main results

* `TopPair.cubicalHomology_exact_subspace`, `TopPair.cubicalHomology_exact_space`,
  `TopPair.cubicalHomology_exact_relative`: exactness of the long exact sequence.
* `TopPair.injective_homologyMap_cokernel_π_of_isZero`: if the subspace has no homology in degree
  `n`, the map `Hₙ(X) ⟶ Hₙ(X, A)` is injective.
* `TopPair.singularCubicalHomologyIso_hom_cubicalHomologyδ`: compatibility of the connecting
  morphisms with the comparison.
* `TopPair.exists_boundary_eq_of_cubicalHomologyδ_eq`,
  `TopPair.exists_boundary_eq_of_singularHomologyδ_eq`: relative classes lift to chains with a
  prescribed boundary.
* `TopPair.exists_sub_eq_boundary_add_map`: such chains are unique up to boundaries and cycles of
  the subspace.
* `TopPair.IsCubicalRepresentative.cubicalHomologyδ_eq`: the connecting morphism sends the class
  of a relative cycle to the class of its boundary, read in the subspace.
* `TopPair.cubicalHomologyδ_homologyπ_cubicalCycleOfCube`: the connecting morphism sends the class
  of a relative cube to the class of its boundary.
* `TopPair.isIso_cubicalHomologyδ_of_contractibleSpace_of_ne_zero`,
  `TopPair.isIso_cubicalHomologyδ_of_contractibleSpace`: with contractible ambient space, the
  connecting morphism `Hₘ₊₁(X, A) ⟶ Hₘ(A)` is an isomorphism for `m ≥ 1`.
* `TopPair.isIso_homologyMap_cubicalChainComplexMap_excisionMap`,
  `TopPair.isIso_homologyMap_cubicalChainComplexMap_excisionMap_compl`: excision.

* `TopPair.singularCubicalHomologyIso_inv_singularHomologyδ`: compatibility of connecting
  morphisms in the inverse comparison direction.
* `TauCeti.chainComplexMap_ι_toSmallSingularSubcomplex_cubicalToSingular`: the comparison respects
  the inclusion of chains supported in one member of a family into all singular chains.

## References

* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Princeton, 1952,
  Chapters I–III and VII.
* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti Topology

universe u

namespace TopPair

variable (k : Type u) [Ring k] (P : TopPair.{u})

/-! ### The long exact sequence of a pair -/

/-- The **connecting morphism** `Hₙ(X, A) ⟶ Hₘ(A)` of the long exact sequence of a pair in cubical
homology, for `m + 1 = n`. -/
def cubicalHomologyδ (n m : ℕ) (h : m + 1 = n := by lia) :
    (P.cubicalChainComplex k).homology n ⟶
      ((normalizedCubicalChainComplex k).obj P.snd).homology m :=
  (shortExact_cubicalChainComplexShortComplex k P).δ n m h

/-- The map to relative homology followed by the connecting morphism is zero. -/
@[reassoc (attr := simp)]
theorem comp_cubicalHomologyδ (n m : ℕ) (h : m + 1 = n := by lia) :
    HomologicalComplex.homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map P.map)) n ≫
      P.cubicalHomologyδ k n m h = 0 :=
  (shortExact_cubicalChainComplexShortComplex k P).comp_δ n m h

/-- Exactness at the relative cubical homology. -/
theorem cubicalHomology_exact_relative (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map P.map)) n)
      (P.cubicalHomologyδ k n m h)
      (P.comp_cubicalHomologyδ k n m h)).Exact :=
  (shortExact_cubicalChainComplexShortComplex k P).homology_exact₃ n m h

/-- **The connecting morphisms of cubical and singular homology correspond** under the comparison
isomorphisms. -/
theorem singularCubicalHomologyIso_hom_cubicalHomologyδ (n m : ℕ) (h : m + 1 = n := by lia) :
    (singularCubicalHomologyIso k P n).hom ≫ P.cubicalHomologyδ k n m h =
      (P.shortExact_singularChainComplexShortComplex (ModuleCat.of k k)).δ n m h ≫
        (TauCeti.singularCubicalHomologyIso k P.snd m).hom := by
  rw [singularCubicalHomologyIso_hom, TauCeti.singularCubicalHomologyIso_hom,
    ← singularToCubicalShortComplex_τ₁, ← singularToCubicalShortComplex_τ₃]
  exact (HomologicalComplex.HomologySequence.δ_naturality (singularToCubicalShortComplex k P)
    (P.shortExact_singularChainComplexShortComplex _)
    (shortExact_cubicalChainComplexShortComplex k P) n m h).symm

/-- The inverse cubical comparison intertwines the singular and cubical connecting maps. -/
@[reassoc]
theorem singularCubicalHomologyIso_inv_singularHomologyδ (n m : ℕ)
    (h : m + 1 = n := by lia) :
    (singularCubicalHomologyIso k P n).inv ≫
        P.singularHomologyδ (ModuleCat.of k k) n m h =
      P.cubicalHomologyδ k n m h ≫ (TauCeti.singularCubicalHomologyIso k P.snd m).inv := by
  have key : (singularCubicalHomologyIso k P n).hom ≫ P.cubicalHomologyδ k n m h =
      P.singularHomologyδ (ModuleCat.of k k) n m h ≫
        (TauCeti.singularCubicalHomologyIso k P.snd m).hom :=
    singularCubicalHomologyIso_hom_cubicalHomologyδ k P n m h
  apply (Iso.eq_comp_inv (TauCeti.singularCubicalHomologyIso k P.snd m)).2
  exact (Category.assoc _ _ _).trans
    ((congrArg ((singularCubicalHomologyIso k P n).inv ≫ ·) key.symm).trans
      (Iso.inv_hom_id_assoc _ _))

/-! ### Chains with a prescribed boundary -/

/-! ### The connecting morphism of a relative cube -/

variable {k P} in
/-- **The connecting morphism on a representative.** If a chain `s` of `X` represents a relative
class `μ` of `Hₙ₊₁(X, A)`, and `w` is an `n`-cycle of `A` whose image in `X` is the boundary of
`s`, then the connecting morphism sends `μ` to the class of `w`. -/
theorem IsCubicalRepresentative.cubicalHomologyδ_eq {n : ℕ}
    {s : NormalizedCubicalChain P.fst k (n + 1)} {μ : (P.cubicalChainComplex k).homology (n + 1)}
    (hs : P.IsCubicalRepresentative k s μ)
    (w : ((normalizedCubicalChainComplex k).obj P.snd).cycles n)
    (hw : NormalizedCubicalChain.map k P.map.hom n
        ((((normalizedCubicalChainComplex k).obj P.snd).iCycles n).hom w) =
      NormalizedCubicalChain.boundary P.fst k n s) :
    (P.cubicalHomologyδ k (n + 1) n).hom μ =
      (((normalizedCubicalChainComplex k).obj P.snd).homologyπ n).hom w := by
  obtain ⟨r, hr, rfl⟩ := (isCubicalRepresentative_iff _ _).1 hs
  exact (shortExact_cubicalChainComplexShortComplex k P).moduleCat_δ_homologyπ (n + 1) n rfl r
    ((normalizedCubicalChainComplexXEquiv P.fst (n + 1)).symm s) hr w
    ((normalizedCubicalChainComplex_map_f_apply P.map n _).trans
      (hw.trans (normalizedCubicalChainComplex_obj_d_apply P.fst n s).symm))

variable {P} in
/-- **The connecting morphism of a relative cube is its boundary.** For a singular cube `c` of `X`
sending the boundary of the cube into `A`, the connecting morphism `Hₘ₊₁(X, A) ⟶ Hₘ(A)` sends the
class of `c` to the class of its boundary, read in `A`. -/
theorem cubicalHomologyδ_homologyπ_cubicalCycleOfCube {m : ℕ} (c : SingularCube P.fst (m + 1))
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map)) :
    (P.cubicalHomologyδ k (m + 1) m).hom
        (((P.cubicalChainComplex k).homologyπ (m + 1)).hom (cubicalCycleOfCube k c hc)) =
      (((normalizedCubicalChainComplex k).obj P.snd).homologyπ m).hom
        (cubicalBoundaryCycleOfCube k c hc) :=
  IsCubicalRepresentative.cubicalHomologyδ_eq (s := NormalizedCubicalChain.ofCube P.fst k c)
    ((isCubicalRepresentative_iff _ _).2 ⟨cubicalCycleOfCube k c hc, by
      rw [iCycles_cubicalCycleOfCube, cubicalChainOfCube_def,
        normalizedCubicalChainComplexXEquiv_symm_apply], rfl⟩) _
    (by rw [iCycles_cubicalBoundaryCycleOfCube, map_cubicalBoundaryChainOfCube])

/-! ### Excision -/

variable {k}

end TopPair

namespace TauCeti

variable {k : Type u} [Ring k]

/-- The comparison of chains in a subset, followed by its inclusion into small singular chains
and then all singular chains, is the comparison of their pushforward to the ambient space.
No openness or covering hypothesis is needed for this support factorization. -/
theorem chainComplexMap_ι_toSmallSingularSubcomplex_cubicalToSingular {X : TopCat.{u}} {ι :
  Type*} (F : ι → Set X)
    {S : Set X} {i : ι} (hS : S ⊆ F i) (n : ℕ)
    (c : NormalizedCubicalChain (TopCat.of S) k n) :
    (SSet.chainComplexMap (X.smallSingularSubcomplex F).ι (ModuleCat.of k k)).f n
      ((SSet.chainComplexMap (TopCat.toSmallSingularSubcomplex F hS) (ModuleCat.of k k)).f n
        (((cubicalToSingular k).app (TopCat.of S)).f n c)) =
    ((cubicalToSingular k).app X).f n
      (NormalizedCubicalChain.map k (ContinuousMap.subtypeVal S) n c) := by
  let v := ((cubicalToSingular k).app (TopCat.of S)).f n c
  have hm : (SSet.chainComplexMap (TopCat.toSmallSingularSubcomplex F hS) (ModuleCat.of k k)).f n ≫
      (SSet.chainComplexMap (X.smallSingularSubcomplex F).ι (ModuleCat.of k k)).f n =
      (SSet.chainComplexMap
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal S))) (ModuleCat.of k k)).f n
          := by
    rw [← HomologicalComplex.comp_f, ← Functor.map_comp,
      TopCat.toSmallSingularSubcomplex_ι]
  exact (ConcreteCategory.congr_hom hm v).trans
    (cubicalToSingular_app_f_map (TopCat.ofHom (ContinuousMap.subtypeVal S)) n c).symm

end TauCeti
