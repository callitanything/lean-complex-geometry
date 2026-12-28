/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/Thom/Class.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Basic
public import TauCeti.Topology.Category.TopPair.ContinuousLinearEquiv
public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Topology.VectorBundle.Trivialization
public import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Linear

/-!
# Thom classes of trivial and trivializable bundles

The trivial bundle `B × F → B` with finite-dimensional real fibre `F` of rank `r` has Thom pair
`(B × F, B × (F ∖ {0}))`, and the projection to the fibre is a map of pairs
`(B × F, B × (F ∖ {0})) ⟶ (F, F ∖ {0})` (`TauCeti.trivialThomPairMap`). Restricted to the fibre over
any point, it is the identity of `(F, F ∖ {0})`. So the pull-back `p^* u` of a class
`u ∈ Hʳ(F, F ∖ {0})` restricts to `u` on every fibre, and it is a Thom class
(`TauCeti.IsThomClass`) exactly when `u` generates `Hʳ(F, F ∖ {0})`, provided the base is nonempty
(`TauCeti.isThomClass_singularCohomologyMap_trivialThomPairMap_iff`).

With coefficients in a commutative ring `k`, the local cohomology `Hʳ(F, F ∖ {0}; k, k)` is one
copy of `k` (`TauCeti.singularCohomologyComplSingletonFinrankEquivSelf`), so it has a generator,
and every trivial bundle has a Thom class (`TauCeti.exists_isThomClass_trivial`). This is the local
model of the Thom isomorphism: a vector bundle is locally trivial, and an orientation selects a
compatible family of these local Thom classes.

A trivialization `e` of a real vector bundle `E` over the whole base is linear on the fibres, so it
gives an isomorphism of Thom pairs `(E, E₀) ≅ (B × F, B × (F ∖ {0}))`
(`Bundle.Trivialization.thomPairIso`), restricting on each fibre to the linear isomorphism
`E_b ≅ F` (`Bundle.Trivialization.fiberThomPairMap_comp_thomPairIso_hom`). Pulling back along it
identifies the Thom classes of `E` with those of the trivial bundle
(`Bundle.Trivialization.isThomClass_singularCohomologyMap_thomPairIso_hom_iff`), so a bundle with
a global trivialization has a Thom class (`Bundle.Trivialization.exists_isThomClass`). Any
trivialization pulls back to a global trivialization of the restriction of `E` to its base set, so
these restrictions have Thom classes (`Bundle.Trivialization.exists_isThomClass_pullback_baseSet`):
these are the local Thom classes over trivializing open sets that the Mayer–Vietoris argument of
Milnor and Stasheff (§10) glues to a Thom class of a general oriented bundle. The gluing over
finite trivializing covers is in `TauCeti.Topology.VectorBundle.MayerVietoris.Basic`.

The gluing works with the Thom pair `(E|_W, E₀|_W)` of the restriction of `E` to a subset `W` of
the base (`TauCeti.thomPairOver`). When `W` lies in the base set of a linear trivialization `e`,
the trivialization identifies this pair with the Thom pair `(W × F, W × (F ∖ {0}))` of the product
bundle (`Bundle.Trivialization.thomPairOverIso`), which on the fibre over `b ∈ W` is the
isomorphism of fibre pairs given by `e` at `b`
(`Bundle.Trivialization.fiberThomPairOverMap_comp_thomPairOverIso_hom`). Pulling back a class of
`(F, F ∖ {0})` along it gives classes over `W` with prescribed restrictions to the fibres
(`Bundle.Trivialization.exists_singularCohomology_thomPairOver_fiber`), and a class over `W` in the
top degree is determined by those restrictions
(`Bundle.Trivialization.singularCohomology_thomPairOver_ext`).
A continuous map `f : X → E` over `W`, nonzero off a set `S ⊆ X`, such as a section on `W`, is a
map of pairs `(X, X ∖ S) ⟶ (E|_W, E₀|_W)` (`TauCeti.thomPairOverMapOfNeZero`), which `e` reads as
its fibre coordinate `x ↦ (e (f x)).2` (`TauCeti.thomPairOverMapOfNeZero_comp_thomPairOverIso`);
for a section `s` this is `TauCeti.fiberCoord`.
In homology, a class of `(F, F ∖ {0})` read through `e` as a class of the fibre pair over `b`
has an image in `H_d(E|_W, E₀|_W)`, `d = dim F`, which does not change as `b` moves along a path in
`W` within the base set of `e` (in `Bundle.Trivialization`,
`singularHomologyMap_complZeroPairIso_inv_comp_fiberThomPairOverMap_eq_of_joinedIn`).

The Thom pair of the trivial bundle is that of the product bundle `B × F`
(`TauCeti.trivialThomPairIso`), whose cohomology is computed up to the rank in
`TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Basic`. With coefficients `Hom(C(-; R), M)` for
`k`-modules `R` and `M`, `R` projective, this gives the two facts about a trivializable bundle that
the gluing uses: `Hⁿ(E, E₀) = 0` for `n < r`
(`Bundle.Trivialization.isZero_singularCohomology_thomPair`), and a class of `Hʳ(E, E₀)`, for
instance a Thom class, is determined by its restrictions to the fibres
(`Bundle.Trivialization.singularCohomology_thomPair_ext`).

Two linear trivializations whose base sets contain `b` read a class of `(F, F ∖ {0})` as classes of
the fibre pair over `b` differing by the sign of the determinant of their coordinate change at `b`
(`Bundle.Trivialization.singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul`): an invertible
linear map acts on `Hⁿ(F, F ∖ {0})` by the sign of its determinant. This is the transition rule
for the fibre classes of an oriented bundle. When `2 = 0` in the coefficients the sign is invisible,
and any two linear trivializations read a class of `(F, F ∖ {0})` as the same class of the fibre
pair (`Bundle.Trivialization.singularCohomologyMap_complZeroPairIso_hom_eq_of_two_eq_zero`). In
homology, the maps `Hₙ(E_b, E_b ∖ {0}) ⟶ Hₙ(F, F ∖ {0})` induced by the two trivializations differ
by the same sign
(`Bundle.Trivialization.singularHomologyMap_complZeroPairIso_hom_eq_sign_det_smul`).

## Main definitions and results

* `TauCeti.trivialThomPairMap`: the projection of the Thom pair of the trivial bundle onto the
  fibre pair `(F, F ∖ {0})`.
* `TauCeti.fiberThomPairMap_comp_trivialThomPairMap`: the projection restricts to the identity on
  every fibre.
* `TauCeti.isThomClass_singularCohomologyMap_trivialThomPairMap_iff`: the pull-back of a class of
  the fibre pair is a Thom class iff that class generates.
* `TauCeti.exists_isThomClass_trivial`: the trivial bundle has a Thom class with coefficients in
  any commutative ring.
* `Bundle.Trivialization.thomPairIso`: the isomorphism of Thom pairs given by a trivialization over
  the whole base.
* `Bundle.Trivialization.isThomClass_singularCohomologyMap_thomPairIso_hom_iff`: it identifies the
  Thom classes of the bundle with those of the trivial bundle.
* `Bundle.Trivialization.exists_isThomClass`: a bundle with a global trivialization has a Thom
  class.
* `Bundle.Trivialization.exists_isThomClass_pullback_baseSet`: the restriction of a bundle to the
  base set of any trivialization has a Thom class.
* `TauCeti.trivialThomPairIso`: the Thom pair of the trivial bundle is that of the product bundle.
* `Bundle.Trivialization.isZero_singularCohomology_thomPair`: the relative cohomology of the Thom
  pair of a trivializable bundle vanishes below the rank.
* `Bundle.Trivialization.singularCohomology_thomPair_ext`: a class of a trivializable bundle in
  degree the rank is determined by its restrictions to the fibres.
* `Bundle.Trivialization.thomPairOverIso`: over a subset of the base set of a linear
  trivialization, the Thom pair of the restriction is the Thom pair of a product bundle.
* `Bundle.Trivialization.exists_singularCohomology_thomPairOver_fiber`: local classes over a
  trivializing set with prescribed restrictions to the fibres.
* `Bundle.Trivialization.singularCohomology_thomPairOver_ext`: over a trivializing set, a class in
  the top degree is determined on the fibres.
* `TauCeti.fiberCoord`: the fibre coordinate `x ↦ (e (s x)).2` of a section `s` in a linear
  trivialization `e`, on a set `U` inside its base set.
* `TauCeti.thomPairOverMapOfNeZero`: a map into the total space over `W`, nonzero off a set `S`,
  as a map of pairs into the Thom pair of `E` over `W`.
* `TauCeti.thomPairOverMapOfNeZero_comp`: followed by the inclusion into the Thom pair of `E`, it
  is `TauCeti.thomPairMapOfNeZero`;
  `TauCeti.thomPairOverMapOfNeZero_comp_thomPairOverIso`: read in a linear trivialization `e`, it
  is the fibre coordinate of the map.
* `singularHomologyMap_complZeroPairIso_inv_comp_fiberThomPairOverMap_eq_of_joinedIn` (in
  `Bundle.Trivialization`): in homology, the fibre classes read through a trivialization are
  constant along paths in `W` within its base set.
* `Bundle.Trivialization.singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul`: fibre classes
  read in two trivializations differ by the sign of the coordinate change.
* `Bundle.Trivialization.singularCohomologyMap_complZeroPairIso_hom_eq_of_two_eq_zero`: when
  `2 = 0` in the coefficients, fibre classes read in two trivializations agree.
* `Bundle.Trivialization.singularHomologyMap_complZeroPairIso_hom_eq_sign_det_smul`: the maps on
  the homology of the fibre pairs induced by two linear trivializations differ by the same sign.
* `TauCeti.fiberCohomologyEquivSelf`: with coefficients in a commutative ring `K`, the top-degree
  cohomology of a fibre pair `(E_b, E_b ∖ {0})` is a copy of `K`.
* `TauCeti.IsThomClass.ne_zero`: over a nonempty base, a Thom class with coefficients in a
  nontrivial ring is nonzero.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (the Thom isomorphism, first for trivial bundles).
* A. Hatcher, *Vector Bundles and K-Theory*, §4.D (Thom classes).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Module

universe w v u

namespace TauCeti

variable (B : Type w) [TopologicalSpace B] (F : Type w) {C : Type u} [Category.{v} C]
  [HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*} [Ring k] [Linear k C] {M : C}

section Projection

variable [TopologicalSpace F] [Zero F]

end Projection

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

end TauCeti

namespace Bundle.Trivialization

open TauCeti

section Geometry

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {B : Type w} [TopologicalSpace B] {F : Type w}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (e : Trivialization F (π F E)) [e.IsLinear 𝕜]

end Geometry

section ThomPairOver

variable (R : Type*) [Semiring R] {B : Type w} [TopologicalSpace B] {F : Type w}
  [TopologicalSpace F] [AddCommMonoid F] [Module R F] {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module R (E b)]
  (e : Trivialization F (π F E)) [e.IsLinear R] {W : Set B} (hW : W ⊆ e.baseSet)

/-- The map of pairs `(E|_W, E₀|_W) ⟶ (W × F, W × (F ∖ {0}))` given by a linear trivialization
whose base set contains `W`. -/
private def thomPairOverHom : thomPairOver F E W ⟶ prodThomPair W F :=
  TopPair.ofHom (TopCat.isoOfHomeo (e.preimageHomeomorph hW)).hom
    (TopCat.ofHom ⟨fun v ↦ ⟨e.preimageHomeomorph hW ⟨v.val, v.property.1⟩, by
      simpa [preimageHomeomorph_apply] using
        (e.snd_apply_ne_zero_iff R (hW v.property.1)).2 (mem_zeroSectionCompl.1 v.property.2)⟩,
      by fun_prop⟩) (by ext; rfl)

/-- Over a subset `W` of the base set of a linear trivialization `e`, the trivialization identifies
the Thom pair `(E|_W, E₀|_W)` of the restriction with the Thom pair `(W × F, W × (F ∖ {0}))` of the
product bundle. -/
def thomPairOverIso : thomPairOver F E W ≅ prodThomPair W F :=
  have : IsIso (TopPair.Hom.fst (e.thomPairOverHom R hW)) := (TopCat.isoOfHomeo _).isIso_hom
  have := TopPair.isIso_of_isIso_fst_of_surjective_snd (e.thomPairOverHom R hW) fun p ↦ by
    let v := (e.preimageHomeomorph hW).symm p.val
    have hv : e.preimageHomeomorph hW v = p.val := Homeomorph.apply_symm_apply _ _
    refine ⟨⟨v.val, v.property, mem_zeroSectionCompl.2 ((e.snd_apply_ne_zero_iff R
        (hW v.property)).1 ?_)⟩,
      Subtype.ext hv⟩
    simpa [preimageHomeomorph_apply, ← hv] using p.property
  asIso (e.thomPairOverHom R hW)

@[simp]
theorem thomPairOverIso_hom_fst_apply (v : π F E ⁻¹' W) :
    TopPair.Hom.fst (e.thomPairOverIso R hW).hom v = (⟨v.val.proj, v.property⟩, (e v).2) :=
  e.preimageHomeomorph_apply hW v

end ThomPairOver

section ThomPairOverFiber

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {B : Type w} [TopologicalSpace B] {F : Type w}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (e : Trivialization F (π F E)) [e.IsLinear 𝕜] {W : Set B} (hW : W ⊆ e.baseSet)

/-- On the fibre over a point `b ∈ W`, the identification of `(E|_W, E₀|_W)` with the Thom pair of
the product bundle `W × F` is the isomorphism of fibre pairs `(E_b, E_b ∖ {0}) ≅ (F, F ∖ {0})`
given by the trivialization at `b`. -/
@[reassoc]
theorem fiberThomPairOverMap_comp_thomPairOverIso_hom {b : B} (hb : b ∈ W) :
    fiberThomPairOverMap F E hb ≫ (e.thomPairOverIso 𝕜 hW).hom =
      (e.continuousLinearEquivAt 𝕜 b (hW hb)).complZeroPairIso.hom ≫
        prodThomPairFiberMap F (⟨b, hb⟩ : W) := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun (x : E b) ↦ ?_)
  -- Both sides send `x : E_b` to `(b, e x)`. The carriers of the pairs agree with `E_b`, `F` and
  -- the subspaces of the total space only up to unfolding, so first split each composite into
  -- its evaluations.
  change TopPair.Hom.fst (e.thomPairOverIso 𝕜 hW).hom
      (TopPair.Hom.fst (fiberThomPairOverMap F E hb) x) =
    TopPair.Hom.fst (prodThomPairFiberMap F (⟨b, hb⟩ : W))
      (TopPair.Hom.fst (e.continuousLinearEquivAt 𝕜 b (hW hb)).complZeroPairIso.hom x)
  rw [fiberThomPairOverMap_fst_apply, thomPairOverIso_hom_fst_apply,
    ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply,
    prodThomPairFiberMap_fst_apply, continuousLinearEquivAt_apply]

/-- The inverse form of `Bundle.Trivialization.fiberThomPairOverMap_comp_thomPairOverIso_hom`: on
the fibre over `b ∈ W`, the identification of the Thom pair of `W × F` with `(E|_W, E₀|_W)` is the
inverse of the isomorphism of fibre pairs given by the trivialization at `b`. -/
@[reassoc]
theorem prodThomPairFiberMap_comp_thomPairOverIso_inv (b : W) :
    prodThomPairFiberMap F b ≫ (e.thomPairOverIso 𝕜 hW).inv =
      (e.continuousLinearEquivAt 𝕜 b (hW b.property)).complZeroPairIso.inv ≫
        fiberThomPairOverMap F E b.property := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
    e.fiberThomPairOverMap_comp_thomPairOverIso_hom 𝕜 hW b.property]

include hW in
/-- **Local classes over a trivializing set.** For `W` contained in the base set of a linear
trivialization, every class `g ∈ Hⁿ(F, F ∖ {0})` pulls back, along the trivialization followed by
the projection to the fibre, to a class of `Hⁿ(E|_W, E₀|_W)` whose restriction to the fibre pair
over each `b ∈ W` is the image of `g` under the isomorphism of fibre pairs
`(E_b, E_b ∖ {0}) ≅ (F, F ∖ {0})` given by the trivialization. For `g` a generator in degree
`dim F` these are local Thom classes. -/
theorem exists_singularCohomology_thomPairOver_fiber {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*} [Ring k] [Linear k C] {M : C}
    {n : ℕ} (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R k M n) :
    ∃ u : (thomPairOver F E W).singularCohomology R k M n, ∀ b (hb : b ∈ W),
      TopPair.singularCohomologyMap (fiberThomPairOverMap F E hb) n u =
        TopPair.singularCohomologyMap
          (e.continuousLinearEquivAt 𝕜 b (hW hb)).complZeroPairIso.hom n g := by
  refine ⟨TopPair.singularCohomologyMap ((e.thomPairOverIso 𝕜 hW).hom ≫ prodThomPairSnd W F) n g,
    fun b hb ↦ ?_⟩
  rw [← TopPair.singularCohomologyMap_comp_apply,
    e.fiberThomPairOverMap_comp_thomPairOverIso_hom_assoc 𝕜 hW hb,
    prodThomPairFiberMap_comp_prodThomPairSnd, Category.comp_id]

end ThomPairOverFiber

section ThomPairOverFiberHomology

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (e : Trivialization F (π F E)) [e.IsLinear ℝ] {C : Type u} [Category.{v} C]
  [HasCoproducts.{w} C] [Abelian C] (R : C)

end ThomPairOverFiberHomology

section ThomPairOverExt

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (e : Trivialization F (π F E)) [e.IsLinear ℝ] {W : Set B} (hW : W ⊆ e.baseSet)
  {K : Type*} [CommRing K] [Linear K (ModuleCat.{w} K)] {R' M' : ModuleCat.{w} K}
  [Module.Projective K R']

include hW in
/-- **Classes over a trivializing set in the top degree are determined on the fibres**: for `W`
contained in the base set of a linear trivialization, two classes of
`Hʳ(E|_W, E₀|_W; R, M)`, `r = dim F` and `R` projective, whose restrictions to the fibre pair
`(E_b, E_b ∖ {0})` over every point `b ∈ W` agree, are equal. -/
theorem singularCohomology_thomPairOver_ext
    {u v : (thomPairOver F E W).singularCohomology R' K M' (finrank ℝ F)}
    (h : ∀ b (hb : b ∈ W), TopPair.singularCohomologyMap (fiberThomPairOverMap F E hb) _ u =
      TopPair.singularCohomologyMap (fiberThomPairOverMap F E hb) _ v) : u = v := by
  let φ := e.thomPairOverIso ℝ hW
  -- Transport `u` and `v` to the product bundle and compare them there, fibre by fibre.
  have hφu (w : (thomPairOver F E W).singularCohomology R' K M' (finrank ℝ F)) :
      TopPair.singularCohomologyMap φ.hom _ (TopPair.singularCohomologyMap φ.inv _ w) = w := by
    simp [← TopPair.singularCohomologyMap_comp_apply]
  refine (hφu u).symm.trans ((congrArg _ (singularCohomology_prodThomPair_ext fun b ↦ ?_)).trans
    (hφu v))
  simp only [← TopPair.singularCohomologyMap_comp_apply, φ,
    e.prodThomPairFiberMap_comp_thomPairOverIso_inv ℝ hW b]
  simp only [TopPair.singularCohomologyMap_comp_apply, h b b.property]

end ThomPairOverExt

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*} [Ring k]
  [Linear k C] {M : C} {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (e : Trivialization F (π F E)) [e.IsLinear ℝ]

variable [FiniteDimensional ℝ F]

section ProdThomPair

variable {K : Type*} [CommRing K] [Linear K (ModuleCat.{w} K)] (R' M' : ModuleCat.{w} K)
  [Module.Projective K R']

end ProdThomPair

section CoordChange

variable (e' : Trivialization F (π F E)) [e'.IsLinear ℝ] {K : Type*} [CommRing K]
  {R' : ModuleCat.{w} K} {M' : ModuleCat.{w} K} [Module.Projective K R']

end CoordChange

end Bundle.Trivialization

namespace TauCeti

open Set

section FiberCoord

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {s : ∀ b, E b} (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b))
  (e : Trivialization F (π F E)) [e.IsLinear ℝ]

/-- The fibre coordinate `x ↦ (e (s x)).2` of a section `s` in a trivialization `e`, on a set `U`
inside the base set of `e`. -/
def fiberCoord {U : Set B} (hUe : U ⊆ e.baseSet) : C(U, F) :=
  ⟨fun x ↦ (e (TotalSpace.mk' F x.val (s x.val))).2,
    continuous_snd.comp ((e.continuousOn.comp_continuous (hs.comp continuous_subtypeVal)
      fun x ↦ e.mem_source.2 (hUe x.property)))⟩

omit [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] [e.IsLinear ℝ] in
@[simp]
theorem fiberCoord_apply {U : Set B} (hUe : U ⊆ e.baseSet) (x : U) :
    fiberCoord hs e hUe x = (e (TotalSpace.mk' F x.val (s x.val))).2 :=
  (rfl)

omit [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The fibre coordinate vanishes exactly where the section does. -/
theorem fiberCoord_eq_zero_iff {U : Set B} (hUe : U ⊆ e.baseSet) (x : U) :
    fiberCoord hs e hUe x = 0 ↔ s x.val = 0 :=
  e.snd_apply_eq_zero_iff ℝ (v := TotalSpace.mk' F x.val (s x.val)) (hUe x.property)

end FiberCoord

section ThomPairOverMapOfNeZero

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] {X : Type w} [TopologicalSpace X] (f : C(X, TotalSpace F E)) {W : Set B}
  (hfW : ∀ x, (f x).proj ∈ W) {S : Set X} (hS : ∀ x ∉ S, (f x).snd ≠ 0)

/-- A continuous map `f : X → E` lying over a set `W` of the base and nonzero off a set `S ⊆ X`,
as a map of pairs `(X, X ∖ S) ⟶ (E|_W, E₀|_W)` into the Thom pair of `E` over `W`. For a section
`s` restricted to `W`, this is `s` as a map of pairs into the Thom pair over `W`. -/
def thomPairOverMapOfNeZero : TopPair.ofSubset (Sᶜ : Set (TopCat.of X)) ⟶ thomPairOver F E W :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x ↦ ⟨f x, hfW x⟩, f.continuous.subtype_mk _⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨f x.val, hfW x.val, mem_zeroSectionCompl.2 (hS x.val x.property)⟩,
      (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩)
    (by ext; rfl)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ b, Module ℝ (E b)] in
@[simp]
theorem thomPairOverMapOfNeZero_fst_apply (x : (TopPair.ofSubset (Sᶜ : Set (TopCat.of X))).fst) :
    TopPair.Hom.fst (thomPairOverMapOfNeZero f hfW hS) x = ⟨f x, hfW x⟩ :=
  (rfl)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ b, Module ℝ (E b)] in
/-- Followed by the inclusion of the Thom pair over `W` into the Thom pair of `E`, the map `f` is
the map of pairs `(X, X ∖ S) ⟶ (E, E₀)` it defines. -/
theorem thomPairOverMapOfNeZero_comp :
    thomPairOverMapOfNeZero f hfW hS ≫ thomPairOverMap F E (subset_univ W) ≫
        (thomPairOverUnivIso F E).hom =
      thomPairMapOfNeZero f hS :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, thomPairOverMapOfNeZero_fst_apply, thomPairOverMap_fst_apply,
      thomPairOverUnivIso_hom_fst_apply, thomPairMapOfNeZero_fst]
    rfl)

include hfW hS in
/-- Read in a linear trivialization `e` whose base set contains `W`, the fibre coordinate
`σ x = (e (f x)).2` of `f` is nonzero off `S`. -/
theorem mapsTo_compl_of_eq_trivialization_snd (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (hW : W ⊆ e.baseSet) {σ : X → F} (hσ : ∀ x, σ x = (e (f x)).2) : MapsTo σ Sᶜ {0}ᶜ :=
  fun x hx h0 ↦ (e.snd_apply_ne_zero_iff ℝ (hW (hfW x))).2 (hS x hx)
    ((hσ x).symm.trans (mem_singleton_iff.1 h0))

/-- Read in a linear trivialization `e` whose base set contains `W`, the map `f` is its fibre
coordinate `σ x = (e (f x)).2`, as a map of pairs `(X, X ∖ S) ⟶ (F, F ∖ {0})`. -/
theorem thomPairOverMapOfNeZero_comp_thomPairOverIso (e : Trivialization F (π F E))
    [e.IsLinear ℝ] (hW : W ⊆ e.baseSet) (σ : C(X, F)) (hσ : ∀ x, σ x = (e (f x)).2) :
    thomPairOverMapOfNeZero f hfW hS ≫ (e.thomPairOverIso ℝ hW).hom ≫ prodThomPairSnd W F =
      TopPair.ofSubsetMap (TopCat.ofHom σ)
        (mapsTo_compl_of_eq_trivialization_snd f hfW hS e hW hσ) :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, thomPairOverMapOfNeZero_fst_apply,
      Trivialization.thomPairOverIso_hom_fst_apply, prodThomPairSnd_fst_apply]
    exact (hσ x).symm.trans (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom σ) _ x).symm)

end ThomPairOverMapOfNeZero

section FiberCohomology

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

end FiberCohomology

end TauCeti
