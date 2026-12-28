/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Category/TopCat/Pushout.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Topology.LocallyFinite
import TauCeti.Topology.Category.TopCat.ClosedEmbedding
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Maps and homotopies out of pushouts in `TopCat`

Let `P = Z ∪_a Y` be a pushout square in `TopCat`, with maps `i : B → Y`, `a : B → Z`,
`j : Y → P` and `k : Z → P`. Continuous maps out of `P` are determined by their restrictions to
`Y` and to `Z`. Since the unit interval `I` is locally compact, the cylinder `I × P` is again a
pushout: a map out of `I × P` is glued from maps out of `I × Y` and `I × Z` which agree along `a`,
as the uncurried form of the map `P → C(I, W)` glued from the curried ones. In particular,
homotopies between maps out of `P` are glued from homotopies on `Y` and on `Z`.

Conversely, a space covered by a closed subspace `A` and finitely many closed pieces `B k`, any two
of which meet only inside `A`, is the pushout of `A` and the coproduct of the `B k` along the parts
`S k` where they meet `A`. This recognizes a space built by attaching finitely many closed pieces,
such as cells or handles, without passing through a quotient. Without the covering hypothesis, a
map out of such a pushout which restricts to closed embeddings on `A` and on finitely many pieces
`B k`, any two of which meet only inside `A`, and meeting `A` only along the `S k`, is still a
closed embedding.

Pushout squares in `TopCat` are local on the corner: over an open subspace of `P` the parts of
the square lying over it form a pushout square, and a square which is a pushout over each member
of an open cover of its corner is a pushout. Geometric pushouts of schemes are local on the target
for this reason.

## Main declarations

* `CategoryTheory.IsPushout.continuousMap_ext`: continuous maps out of a pushout agree when they
  agree on both legs.
* `CategoryTheory.IsPushout.cylinderDesc`: the map out of the cylinder `I × P` glued from
  compatible maps out of `I × Y` and `I × Z`.
* `CategoryTheory.IsPushout.homotopyDesc`: the homotopy between maps out of `P` glued from
  compatible homotopies of their restrictions to `Y` and to `Z`.
* `TopCat.sigmaCylinderDesc`: the map out of the cylinder `I × ∐ⱼ F j` glued from maps out of the
  cylinders `I × F j`.
* `TopCat.exists_glue_of_isClosedEmbedding`: maps out of the pieces of a finite closed cover which
  agree on the overlaps glue to a map out of the whole space.
* `CategoryTheory.IsPushout.of_isClosedEmbedding`: a cover by a closed subspace and finitely many
  closed pieces meeting it along prescribed subspaces is a pushout square.
* `CategoryTheory.IsPushout.of_isClosedEmbedding_of_range_union_range`: a cover by two closed
  subspaces meeting along a prescribed subspace is a pushout square.
* `CategoryTheory.IsPushout.of_isPushout_forget`: a square whose underlying square of sets is a
  pushout, and whose corner carries the final topology of the two maps into it, is a pushout.
* `CategoryTheory.IsPushout.of_exists_desc`: a commutative square whose corner is covered by the
  images of its two sides is a pushout once compatible maps out of the sides glue.
* `CategoryTheory.IsPushout.of_isOpenEmbedding`: a pushout square restricts to a pushout square
  over an open subspace of its corner.
* `CategoryTheory.IsPushout.of_isOpenEmbedding_cover`: a square which restricts to pushout squares
  over the members of an open cover of its corner is a pushout.
* `TauCeti.TopCat.range_union_range_of_isPushout`: the two maps into the corner of a pushout
  jointly cover it, so the corner is compact when both sides are
  (`TauCeti.TopCat.compactSpace_of_isPushout`) and connected when both sides are and the source
  is nonempty (`TauCeti.TopCat.connectedSpace_of_isPushout`).
* `TauCeti.TopCat.secondCountableTopology_of_isPushout`: when both legs are closed embeddings, the
  corner is second countable when both sides are, as the proper image of their disjoint union.
* `TauCeti.TopCat.range_union_iUnion_range_of_isPushout_sigma`,
  `TauCeti.TopCat.exists_eq_inl_or_exists_eq_inr_of_isPushout_sigma`: every point of a pushout of
  `L` and `⨆ᵢ D i` comes from `L` or from one of the `D i`.
* `TauCeti.TopCat.injective_of_isPushout_sigma_of_comp`,
  `TauCeti.TopCat.isClosedEmbedding_of_isPushout_sigma_of_comp`: a map out of the pushout of `L` and
  `⨆ᵢ D i` along `⨆ᵢ A i` restricting to injective maps (resp. closed embeddings) on `L` and on
  the `D i`, with the images of any two `D i` meeting only inside the image of `L` and each
  meeting it only along `A i`, is injective (resp. a closed embedding).
-/

public section

noncomputable section

open unitInterval ContinuousMap

namespace CategoryTheory.IsPushout

universe u

variable {B Y Z P : TopCat.{u}} {i : B ⟶ Y} {a : B ⟶ Z} {j : Y ⟶ P} {k : Z ⟶ P}
  {W : Type u} [TopologicalSpace W]

/-- The pointwise form of the commutativity of a pushout square in `TopCat`. -/
theorem w_apply (h : IsPushout i a j k) (b : B) : j (i b) = k (a b) := by
  simpa using ConcreteCategory.congr_hom h.w b

/-- Two continuous maps out of a pushout in `TopCat` agree as soon as they agree on both legs. -/
theorem continuousMap_ext (h : IsPushout i a j k) {f g : C(P, W)}
    (hj : ∀ y, f (j y) = g (j y)) (hk : ∀ z, f (k z) = g (k z)) : f = g := by
  have : TopCat.ofHom (X := P) (Y := TopCat.of W) f = TopCat.ofHom g :=
    h.hom_ext (by ext y; exact hj y) (by ext z; exact hk z)
  exact congrArg TopCat.Hom.hom this

/-- The map `P → C(I, W)` glued from the curried maps `F` and `G`. -/
private def cylinderCurry (h : IsPushout i a j k) (F : C(I × Y, W)) (G : C(I × Z, W))
    (hFG : ∀ t b, F (t, i b) = G (t, a b)) : P ⟶ TopCat.of C(I, W) :=
  h.desc (TopCat.ofHom (F.comp ContinuousMap.prodSwap).curry)
    (TopCat.ofHom (G.comp ContinuousMap.prodSwap).curry) (by ext b t; exact hFG t b)

/-- The map out of the cylinder `I × P` on a pushout `P = Z ∪_a Y` glued from maps
`F : I × Y → W` and `G : I × Z → W` which agree along the attaching map. Since `I` is locally
compact, it is the uncurried map out of `P` glued from the curried maps into `C(I, W)`; this is the
form in which homotopies are glued on `P`. -/
def cylinderDesc (h : IsPushout i a j k) (F : C(I × Y, W)) (G : C(I × Z, W))
    (hFG : ∀ t b, F (t, i b) = G (t, a b)) : C(I × P, W) :=
  (h.cylinderCurry F G hFG).hom.uncurry.comp ContinuousMap.prodSwap

variable (h : IsPushout i a j k) (F : C(I × Y, W)) (G : C(I × Z, W))
  (hFG : ∀ t b, F (t, i b) = G (t, a b))

/-- On the cylinder over `Y`, the glued map `CategoryTheory.IsPushout.cylinderDesc` is `F`. -/
@[simp]
theorem cylinderDesc_inl (t : I) (y : Y) : h.cylinderDesc F G hFG (t, j y) = F (t, y) := by
  have hy : h.cylinderCurry F G hFG (j y) = (F.comp ContinuousMap.prodSwap).curry y :=
    ConcreteCategory.congr_hom (h.inl_desc _ _ _) y
  exact congrArg (fun g : C(I, W) ↦ g t) hy

/-- On the cylinder over `Z`, the glued map `CategoryTheory.IsPushout.cylinderDesc` is `G`. -/
@[simp]
theorem cylinderDesc_inr (t : I) (z : Z) : h.cylinderDesc F G hFG (t, k z) = G (t, z) := by
  have hz : h.cylinderCurry F G hFG (k z) = (G.comp ContinuousMap.prodSwap).curry z :=
    ConcreteCategory.congr_hom (h.inr_desc _ _ _) z
  exact congrArg (fun g : C(I, W) ↦ g t) hz

/-- A slice of the glued map `CategoryTheory.IsPushout.cylinderDesc` is the map out of `P` which
agrees with the corresponding slices of `F` and `G` on both legs. -/
theorem cylinderDesc_apply_eq (t : I) {w : C(P, W)} (hY : ∀ y, F (t, y) = w (j y))
    (hZ : ∀ z, G (t, z) = w (k z)) (p : P) : h.cylinderDesc F G hFG (t, p) = w p :=
  congrArg (fun g : C(P, W) ↦ g p)
    (h.continuousMap_ext (f := ⟨fun p ↦ h.cylinderDesc F G hFG (t, p), by fun_prop⟩)
      (fun y ↦ by simpa using hY y) (fun z ↦ by simpa using hZ z))

omit hFG in
/-- The homotopy between two maps out of a pushout `P = Z ∪_a Y` glued from homotopies of their
restrictions to `Y` and to `Z` which agree along the attaching map. -/
def homotopyDesc {f g : C(P, W)} (HY : (f.comp j.hom).Homotopy (g.comp j.hom))
    (HZ : (f.comp k.hom).Homotopy (g.comp k.hom)) (hYZ : ∀ t b, HY (t, i b) = HZ (t, a b)) :
    f.Homotopy g where
  toContinuousMap := h.cylinderDesc HY.toContinuousMap HZ.toContinuousMap hYZ
  map_zero_left := h.cylinderDesc_apply_eq _ _ hYZ 0 (by simp) (by simp)
  map_one_left := h.cylinderDesc_apply_eq _ _ hYZ 1 (by simp) (by simp)

omit hFG in
/-- On `Z`, the glued homotopy `CategoryTheory.IsPushout.homotopyDesc` is `HZ`. -/
@[simp]
theorem homotopyDesc_apply_inr {f g : C(P, W)} (HY : (f.comp j.hom).Homotopy (g.comp j.hom))
    (HZ : (f.comp k.hom).Homotopy (g.comp k.hom)) (hYZ : ∀ t b, HY (t, i b) = HZ (t, a b))
    (t : I) (z : Z) : h.homotopyDesc HY HZ hYZ (t, k z) = HZ (t, z) :=
  h.cylinderDesc_inr _ _ hYZ t z

end CategoryTheory.IsPushout

namespace TopCat

open CategoryTheory Set Topology

universe u

section Sigma

open Limits

variable {J : Type u} (F : J → TopCat.{u})

variable {W : Type u} [TopologicalSpace W] {F}

end Sigma

end TopCat

namespace CategoryTheory.IsPushout

section ClosedCover

open Set Topology Limits

universe u

variable {ι : Type u} [Finite ι] {S B : ι → TopCat.{u}} {A X : TopCat.{u}} {g : ∀ k, S k ⟶ A}
  {m : ∀ k, S k ⟶ B k} {i : A ⟶ X} {j : ∀ k, B k ⟶ X}

end ClosedCover

section Forget

open Limits

end Forget

end CategoryTheory.IsPushout

namespace TauCeti.TopCat

section PushoutCover

open CategoryTheory Limits Topology

universe u

variable {A B C P : TopCat.{u}} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ P} {j : C ⟶ P}

end PushoutCover

section PushoutSigma

open CategoryTheory Limits Topology

universe u

variable {ι : Type u} {A D : ι → TopCat.{u}} {L X P : TopCat.{u}} {α : ∀ i, A i ⟶ L}
  {j : ∀ i, A i ⟶ D i} {g : L ⟶ X} {χ : ∀ i, D i ⟶ X} {inl : L ⟶ P} {inr : (∐ D) ⟶ P}
  {φ : P ⟶ X}

/-- Every point of a pushout of `L` and `⨆ᵢ D i` comes from `L` or from one of the `D i`. -/
theorem range_union_iUnion_range_of_isPushout_sigma {W : TopCat.{u}} {f : W ⟶ L} {h : W ⟶ ∐ D}
    (sq : IsPushout f h inl inr) :
    Set.range inl ∪ ⋃ i, Set.range (Sigma.ι D i ≫ inr) = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  obtain ⟨x, hx⟩ | ⟨z, rfl⟩ := Types.eq_or_eq_of_isPushout ((forget TopCat).map_isPushout sq) y
  · exact Or.inl ⟨x, hx⟩
  · obtain ⟨⟨i⟩, d, rfl⟩ := Concrete.colimit_exists_rep (Discrete.functor D) z
    exact Or.inr (Set.mem_iUnion.2 ⟨i, d, rfl⟩)

/-- Every point of a pushout of `L` and `⨆ᵢ D i` is the image of a point of `L` or of one of the
`D i`. This is the pointwise form of
`TauCeti.TopCat.range_union_iUnion_range_of_isPushout_sigma`. -/
theorem exists_eq_inl_or_exists_eq_inr_of_isPushout_sigma {W : TopCat.{u}} {f : W ⟶ L}
    {h : W ⟶ ∐ D} (sq : IsPushout f h inl inr) (y : P) :
    (∃ x, inl x = y) ∨ ∃ i d, inr (Sigma.ι D i d) = y := by
  rcases (range_union_iUnion_range_of_isPushout_sigma sq).symm ▸ Set.mem_univ y with hy | hy
  · exact Or.inl hy
  · obtain ⟨i, d, rfl⟩ := Set.mem_iUnion.1 hy
    exact Or.inr ⟨i, d, rfl⟩

/-- Let `P` be the pushout of `L` and `⨆ᵢ D i` along `⨆ᵢ A i`, and let `φ : P ⟶ X` restrict to
injective maps `g` on `L` and `χ i` on the `D i`, with the ranges of any two `χ i` meeting only
inside the range of `g`. If every point of `D i` carried by `χ i` into the range of `g` lies in the
range of `j i`, then `φ` is injective. -/
theorem injective_of_isPushout_sigma_of_comp (hg : Function.Injective g)
    (hχ : ∀ i, Function.Injective (χ i))
    (hχχ : Pairwise fun i i' ↦ Set.range (χ i) ∩ Set.range (χ i') ⊆ Set.range g)
    (hmeet : ∀ i d, χ i d ∈ Set.range g → d ∈ Set.range (j i))
    (sq : IsPushout (Sigma.desc α) (Limits.Sigma.map j) inl inr) (hinl : inl ≫ φ = g)
    (hinr : ∀ i, Sigma.ι D i ≫ inr ≫ φ = χ i) : Function.Injective φ := by
  have hinl' (x : L) : φ (inl x) = g x := by rw [← hinl, ConcreteCategory.comp_apply]
  have hinr' (i : ι) (d : D i) : φ (inr (Sigma.ι D i d)) = χ i d := by
    rw [← hinr, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  -- A point of `L` and a point of `D i` with the same image in `X` are identified in the pushout.
  have hglue (x : L) (i : ι) (d : D i) (h : g x = χ i d) : inl x = inr (Sigma.ι D i d) := by
    obtain ⟨a, rfl⟩ := hmeet i d ⟨x, h⟩
    have hsq : inl (α i a) = inr (Sigma.ι D i (j i a)) := by
      simpa [Sigma.ι_map_apply] using ConcreteCategory.congr_hom sq.w (Sigma.ι A i a)
    have ha : g (α i a) = g x := by rw [← hinl', hsq, hinr', h]
    rwa [← hg ha]
  intro a b hab
  rcases exists_eq_inl_or_exists_eq_inr_of_isPushout_sigma sq a with ⟨x, rfl⟩ | ⟨i, d, rfl⟩ <;>
    rcases exists_eq_inl_or_exists_eq_inr_of_isPushout_sigma sq b with
      ⟨x', rfl⟩ | ⟨i', d', rfl⟩
  · rw [hinl', hinl'] at hab
    rw [hg hab]
  · rw [hinl', hinr'] at hab
    exact hglue x i' d' hab
  · rw [hinl', hinr'] at hab
    exact (hglue x' i d hab.symm).symm
  · rw [hinr', hinr'] at hab
    rcases eq_or_ne i i' with rfl | hii'
    · rw [hχ i hab]
    -- Points of two different cells with the same image lie over a common point of `L`.
    obtain ⟨x, hx⟩ := hχχ hii' ⟨⟨d, rfl⟩, d', hab.symm⟩
    exact (hglue x i d hx).symm.trans (hglue x i' d' (hx.trans hab))

/-- Let `P` be the pushout of `L` and `⨆ᵢ D i` along `⨆ᵢ A i`, for finitely many `i`, and let
`φ : P ⟶ X` restrict to closed embeddings `g` on `L` and `χ i` on the `D i`, with the ranges of
any two `χ i` meeting only inside the range of `g`. If every point of `D i` carried by `χ i` into
the range of `g` lies in the range of `j i`, then `φ` is a closed embedding. -/
theorem isClosedEmbedding_of_isPushout_sigma_of_comp [Finite ι] (hg : IsClosedEmbedding g)
    (hχ : ∀ i, IsClosedEmbedding (χ i))
    (hχχ : Pairwise fun i i' ↦ Set.range (χ i) ∩ Set.range (χ i') ⊆ Set.range g)
    (hmeet : ∀ i d, χ i d ∈ Set.range g → d ∈ Set.range (j i))
    (sq : IsPushout (Sigma.desc α) (Limits.Sigma.map j) inl inr) (hinl : inl ≫ φ = g)
    (hinr : ∀ i, Sigma.ι D i ≫ inr ≫ φ = χ i) : IsClosedEmbedding φ := by
  have hinl' (x : L) : φ (inl x) = g x := by rw [← hinl, ConcreteCategory.comp_apply]
  have hinr' (i : ι) (d : D i) : φ (inr (Sigma.ι D i d)) = χ i d := by
    rw [← hinr, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  refine .of_continuous_injective_isClosedMap φ.hom.continuous
    (injective_of_isPushout_sigma_of_comp hg.injective (fun i ↦ (hχ i).injective) hχχ hmeet sq
      hinl hinr)
    fun C hC ↦ ?_
  -- A closed set of the pushout is carried onto the union of the images of its finitely many
  -- pieces in `L` and in the `D i`, each closed in `X`.
  have hC' : φ '' C = g '' (inl ⁻¹' C) ∪ ⋃ i, χ i '' ((inr ∘ Sigma.ι D i) ⁻¹' C) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases exists_eq_inl_or_exists_eq_inr_of_isPushout_sigma sq z with
        ⟨x, rfl⟩ | ⟨i, d, rfl⟩
      · exact Or.inl ⟨x, hz, (hinl' x).symm⟩
      · exact Or.inr (Set.mem_iUnion.2 ⟨i, d, hz, (hinr' i d).symm⟩)
    · rintro (⟨x, hx, rfl⟩ | hy)
      · exact ⟨inl x, hx, hinl' x⟩
      · obtain ⟨i, d, hd, rfl⟩ := Set.mem_iUnion.1 hy
        exact ⟨inr (Sigma.ι D i d), hd, hinr' i d⟩
  rw [hC']
  exact (hg.isClosedMap _ (hC.preimage inl.hom.continuous)).union
    (isClosed_iUnion_of_finite fun i ↦ (hχ i).isClosedMap _
      (hC.preimage (inr.hom.continuous.comp (Sigma.ι D i).hom.continuous)))

end PushoutSigma

end TauCeti.TopCat

namespace CategoryTheory.IsPushout

open Limits Topology

universe u

section OpenRestriction

variable {W X Y Z : TopCat.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

section Restriction

variable {W' X' Y' Z' : TopCat.{u}} {i' : W' ⟶ X'} {j' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
  {ιW : W' ⟶ W} {ιX : X' ⟶ X} {ιY : Y' ⟶ Y} {ιZ : Z' ⟶ Z}

end Restriction

section Cover

variable {κ : Type*} {W' X' Y' Z' : κ → TopCat.{u}} {i' : ∀ k, W' k ⟶ X' k}
  {j' : ∀ k, W' k ⟶ Y' k} {f' : ∀ k, X' k ⟶ Z' k} {g' : ∀ k, Y' k ⟶ Z' k}
  {ιW : ∀ k, W' k ⟶ W} {ιX : ∀ k, X' k ⟶ X} {ιY : ∀ k, Y' k ⟶ Y} {ιZ : ∀ k, Z' k ⟶ Z}

end Cover

end OpenRestriction

end CategoryTheory.IsPushout
