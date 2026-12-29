/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/TopologicalSimplex.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.CategoryTheory.Limits.Shapes.SingleObj
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.Category.TopCat.ULift
public import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
public import TauCeti.Geometry.Convex.ConvexSpace.Defs
public import TauCeti.Geometry.Convex.ConvexSpace.Topology

import TauCeti.Topology.Homotopy.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# The topological simplices and the singular simplices of a space

The topological `n`-simplex is a standard simplex on a finite nonempty type, up to a universe
lift, hence compact, Hausdorff, second-countable, metrizable, contractible (in particular simply
connected), and locally path connected. Every monomorphism in `SimplexCategory` induces a closed
embedding of topological simplices (`SimplexCategory.isClosedEmbedding_toTop_map_of_mono`), and
every point of `Δⁿ` lies in the open interior (`SimplexCategory.toTopInterior`) of a unique face.
The geometric realization `|Δ[n]|` of the standard simplicial simplex, being homeomorphic to it,
is contractible as well. This file also names its initial vertex, records how `SimplexCategory`
monomorphisms and epimorphisms interact with interior points of `Convexity.StdSimplex`, and names
the continuous map on the topological `n`-simplex that underlies a singular `n`-simplex of a space.

## Main declarations

* `SimplexCategory.compactSpace`, `SimplexCategory.metrizableSpace`: compactness and metrizability
  instances on `SimplexCategory.toTop.obj n` (hence Hausdorffness and second-countability).
* `SimplexCategory.isClosedEmbedding_toTop_map_of_mono`, `SimplexCategory.toTopInterior`,
  `SimplexCategory.toTopBoundary`: closed face embeddings and unique open-face decomposition.
* `SimplexCategory.toTopInitialVertex`: the initial vertex of the topological `n`-simplex, and
  `SimplexCategory.toTop_map_toTopInitialVertex_down`: its image under a morphism of simplices.
* `SimplexCategory.exists_mono_stdSimplex_map_eq`, `SimplexCategory.eq_of_mono_stdSimplex_map_eq`,
  `SimplexCategory.eq_of_stdSimplex_map_eq_of_weights_ne_zero`: unique face decomposition and
  pushforward injectivity of interior points of `Convexity.StdSimplex` along `SimplexCategory`
  morphisms.
* `TauCeti.TopCat.simplexMap`: the continuous map underlying a singular simplex, with its
  behaviour under reindexing, pushforward and the lax monoidal structure of `TopCat.toSSet`, and
  the endpoints of the parametrization `SSet.stdSimplex.toSSetObjI` of the unit interval.
* `TauCeti.TopCat.mulActionToSSetObj`: a continuous action on a space acts on its singular
  simplices by translation, freely if it is free on the space
  (`TauCeti.TopCat.isCancelSMul_toSSetObj`).
-/

public section

open CategoryTheory Convexity Topology

open scoped Simplicial

universe u

namespace SimplexCategory

/-- Every topological simplex is contractible, being a universe lift of a standard simplex on a
finite nonempty type. -/
instance contractibleSpace (n : SimplexCategory) : ContractibleSpace (toTop.{u}.obj n) :=
  inferInstanceAs (ContractibleSpace (ULift (StdSimplex ℝ (Fin (n.len + 1)))))

section StdSimplex

variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R]

end StdSimplex

/-- The initial vertex of the topological `n`-simplex: the universe lift of the standard-simplex
vertex `StdSimplex.single 0`. -/
noncomputable def toTopInitialVertex (n : SimplexCategory) : toTop.{u}.obj n :=
  ULift.up (StdSimplex.single 0)

section ULift

universe v

end ULift

end SimplexCategory

namespace TauCeti.TopCat

variable {X Y : TopCat.{u}} {m n : SimplexCategoryᵒᵖ}

/-- The continuous map underlying a singular simplex, defined on the topological simplex
`SimplexCategory.toTop.obj n.unop` rather than on the unlifted model used by
`TopCat.toSSetObjEquiv`, so that it composes directly with the maps `SimplexCategory.toTop.map`. -/
-- The body must stay exposed: the endpoints of a transport inside a simplex, as they appear in
-- `TauCeti.LocalCoefficientSystem.pathTransport_map` and `map_pathTransport`, agree only
-- definitionally, so without it those statements are not type-correct.
@[expose]
noncomputable def simplexMap (σ : (TopCat.toSSet.obj X).obj n) :
    C(SimplexCategory.toTop.{u}.obj n.unop, X) := σ.down.hom

/-- A singular simplex is determined by its underlying continuous map. -/
lemma simplexMap_injective :
    Function.Injective (simplexMap : (TopCat.toSSet.obj X).obj n → _) := by
  intro σ τ h
  exact ULift.ext (ConcreteCategory.hom_injective h)

/-- Pushing a singular simplex forward along a continuous map postcomposes the underlying
continuous map with that map. -/
@[simp]
lemma simplexMap_app (f : X ⟶ Y) (σ : (TopCat.toSSet.obj X).obj n) :
    simplexMap ((TopCat.toSSet.map f).app n σ) = f.hom.comp (simplexMap σ) := rfl

/-- The singular simplex of a product built from two singular simplices by the lax monoidal
structure of the singular simplicial set functor has these two simplices as components. -/
lemma simplexMap_μ_apply (a : (TopCat.toSSet.obj X).obj n) (b : (TopCat.toSSet.obj Y).obj n)
    (p : SimplexCategory.toTop.{u}.obj n.unop) :
    simplexMap ((Functor.LaxMonoidal.μ TopCat.toSSet X Y).app n ⟨a, b⟩) p =
      ((simplexMap a p, simplexMap b p) : X × Y) :=
  Prod.ext congr(simplexMap $(congr($(Functor.Monoidal.μ_fst TopCat.toSSet X Y).app n ⟨a, b⟩)) p)
    congr(simplexMap $(congr($(Functor.Monoidal.μ_snd TopCat.toSSet X Y).app n ⟨a, b⟩)) p)

section Action

variable (E : _root_.TopCat.{u}) (G : Type*) [Monoid G] [MulAction G E] [ContinuousConstSMul G E]

variable {E G}

end Action

section Free

variable {E : _root_.TopCat.{u}} {G : Type*} [Group G] [MulAction G E] [ContinuousConstSMul G E]

end Free

end TauCeti.TopCat

namespace TauCeti

/-- The topological `n`-simplex, the model of the simplicial singular chains in degree `n`. -/
noncomputable abbrev simplexModel (n : ℕ) : TopCat.{u} := SimplexCategory.toTop.{u}.obj ⦋n⦌

/-- The identity singular simplex of the topological simplex. -/
noncomputable def idSimplex (n : ℕ) : (TopCat.toSSet.obj (simplexModel.{u} n)) _⦋n⦌ :=
  ULift.up (𝟙 _)

/-- A singular simplex is the push-forward of the identity simplex along itself. -/
theorem toSSet_map_down_idSimplex {X : TopCat.{u}} {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.map σ.down).app _ (idSimplex n) = σ := by
  apply TopCat.simplexMap_injective
  rw [TopCat.simplexMap_app]
  rfl

end TauCeti
