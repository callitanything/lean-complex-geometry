/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/Orientation/ThomClass.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
public import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
public import TauCeti.Topology.VectorBundle.Orientation.Basic
import TauCeti.Topology.VectorBundle.ModelFiber
import TauCeti.Algebra.Module.Equiv.SpanSingleton
import TauCeti.Topology.VectorBundle.Hom

/-!
# Thom classes of oriented vector bundles

Let `E → B` be a real vector bundle with model fibre `F` of finite dimension `r`, and let `o` be
an orientation of `E` (`TauCeti.VectorBundleOrientation`). Fix an orientation `ω` of `F` and a
class `g ∈ Hʳ(F, F ∖ {0}; R, M)`. A linear trivialization `e` whose base set contains `b`
identifies the fibre pair `(E_b, E_b ∖ {0})` with `(F, F ∖ {0})`, and so reads `g` as a class of
the fibre pair. Two trivializations read `g` as classes differing by the sign of the determinant
of their coordinate change at `b`
(`Bundle.Trivialization.singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul`), and this sign
is `+1` exactly when they read the orientation `o b` as the same orientation of `F`
(`Bundle.Trivialization.sign_det_coordChangeL_eq_one_of_mapOrientation_eq`,
`Bundle.Trivialization.sign_det_coordChangeL_eq_neg_one_of_mapOrientation_eq_neg`). So the class
read off along any trivialization carrying `o b` to `ω`, or the negative of the class read off
along one carrying `o b` to `-ω`, is a class of the fibre pair that depends only on `o b`.

These fibre classes glue to a class of the Thom pair `(E, E₀)` over an arbitrary base, and the
glued class is unique
(`TauCeti.VectorBundleOrientation.existsUnique_singularCohomology_thomPair_fiber`): near each
point the orientation reads as a constant orientation of `F` in the preferred trivialization, so
the local classes over the trivializing sets obtained by pulling back `±g` agree on every fibre
where two of the sets meet. The fibrewise gluing theorem
(`TauCeti.exists_singularCohomology_thomPair_fiber`) assembles them into a global class,
and fibrewise extensionality gives uniqueness.
The glued class is `TauCeti.VectorBundleOrientation.thomClassOfModel`. When `g` generates
`Hʳ(F, F ∖ {0})` it is a Thom class, the Thom class compatible with `o`. In particular **every
oriented real vector bundle has a Thom class with coefficients in any commutative ring**, integral
coefficients included (`TauCeti.VectorBundleOrientation.exists_isThomClass`), for a model fibre
in any universe: the gluing takes place for a model fibre in the universe of the base, to which the
model fibre (`VectorBundle.exists_modelFiber_of_continuousLinearEquiv`) and the orientation
(`TauCeti.VectorBundleOrientation.comap`) are moved. Without an
orientation the existence is established for coefficient rings in which `2 = 0`
(`TauCeti.exists_isThomClass_of_two_eq_zero`), and the uniqueness for coefficient rings with a
single unit, such as `ZMod 2` (`TauCeti.existsUnique_isThomClass_of_subsingleton_units`). For an
oriented plane bundle the Euler class of this Thom class (`TauCeti.eulerClass`) is the Euler class
in `H²(B; ℤ)`.

For a bundle of positive rank `n + 1` with integral coefficients, the generators of the fibre
pairs can be named directly: an orientation of `F` selects a generator of `Hⁿ⁺¹(F, F ∖ {0}; ℤ)`
(`Orientation.localCohomologyClass`), and its pull-back along the isomorphism of fibre pairs given
by a linear trivialization does not depend on the trivialization
(`Orientation.singularCohomologyMap_localCohomologyClass_map_eq`). The *Thom class* of the oriented
bundle (`TauCeti.VectorBundleOrientation.thomClass`) is the class `U ∈ Hⁿ⁺¹(E, E₀; ℤ)` restricting
to these generators on all fibres. It is characterized by its restrictions to the fibres
(`TauCeti.VectorBundleOrientation.eq_thomClass_iff`), it is a Thom class in the sense of
`TauCeti.IsThomClass` (`TauCeti.VectorBundleOrientation.isThomClass_thomClass`), and the opposite
orientation has the opposite Thom class (`TauCeti.VectorBundleOrientation.thomClass_neg`). It lives
in degree `n + 1`, the degree in which the fibre generators are indexed; `TauCeti.IsThomClass` is
stated in degree `finrank ℝ F`, so `isThomClass_thomClass` transports it along
`finrank ℝ F = n + 1`. Integral coefficients are `ULift ℤ`, as for the fibre generators.

## Main definitions

* `TauCeti.VectorBundleOrientation.thomClassOfModel`: the class normalized by an orientation `ω`
  of the model fibre and a class `g ∈ Hʳ(F, F ∖ {0})`.
* `TauCeti.VectorBundleOrientation.thomClass`: the integral Thom class of an oriented real vector
  bundle of positive rank.
* `TauCeti.orientedFiberGenerator`: the generator of `Hᵣ(E_b, E_b ∖ {0}; K)` over any ring `K`
  attached to an orientation of the fibre `E_b`, normalized by an orientation `ω` of the model
  fibre.

## Main results

* In `Bundle.Trivialization`, the lemmas
  `singularCohomologyMap_complZeroPairIso_hom_eq_of_mapOrientation_eq`,
  `singularCohomologyMap_complZeroPairIso_hom_eq_neg_of_mapOrientation_eq_neg` and
  `singularCohomologyMap_complZeroPairIso_hom_eq_of_mapOrientation_eq_or_eq_neg` describe
  the effect of equal or opposite orientation readings in every degree.
* In `Bundle.Trivialization`, the lemmas
  `singularHomologyMap_complZeroPairIso_hom_eq_of_mapOrientation_eq` and
  `singularHomologyMap_complZeroPairIso_hom_eq_neg_of_mapOrientation_eq_neg` are their homology
  counterparts: equal readings induce the same map `Hₙ(E_b, E_b ∖ {0}) ⟶ Hₙ(F, F ∖ {0})`, and
  opposite readings opposite maps;
  `singularHomologyMap_complZeroPairIso_inv_eq_of_mapOrientation_eq` and
  `singularHomologyMap_complZeroPairIso_inv_eq_neg_of_mapOrientation_eq_neg` state the same
  for the inverse maps `Hₙ(F, F ∖ {0}) ⟶ Hₙ(E_b, E_b ∖ {0})`.
* `TauCeti.orientedFiberGenerator_of_mapOrientation_eq` and
  `TauCeti.orientedFiberGenerator_of_mapOrientation_eq_neg`: a linear trivialization reading the
  fibre orientation as `ω` carries its generator to the point class of `1`
  (`TauCeti.complZeroPairPointHom`), and one reading it as `-ω` to the negative; reversing the
  orientation negates the generator (`TauCeti.orientedFiberGenerator_neg`), as does reversing `ω`
  (`TauCeti.orientedFiberGenerator_neg_left`), and the generator spans the fibre homology
  (`TauCeti.span_orientedFiberGenerator`, `TauCeti.orientedFiberGenerator_hom_ext`).
* `TauCeti.singularHomologyMap_complZeroPairIso_hom_orientedFiberGenerator`: a continuous linear
  isomorphism of fibres carries the generator attached to an orientation to the generator attached
  to the transported orientation.
* `TauCeti.VectorBundleOrientation.existsUnique_singularCohomology_thomPair_fiber`: there is a
  unique class of `Hʳ(E, E₀)` restricting on every fibre to the class read off from `g` along
  trivializations carrying the orientation of the fibre to `ω`, and to its negative along those
  carrying it to `-ω`.
* `TauCeti.VectorBundleOrientation.thomClassOfModel`: this class, with fibre restrictions
  `singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq` and
  `singularCohomologyMap_fiberThomPairMap_thomClassOfModel_of_mapOrientation_eq_neg`;
  `eq_thomClassOfModel_of_forall` characterizes it, as does
  `eq_thomClassOfModel_of_forall_exists` reading each fibre in a single trivialization, with
  `exists_singularCohomologyMap_fiberThomPairMap_thomClassOfModel` its reading in any one; and
  `isThomClass_thomClassOfModel` shows that normalization by a generator gives a Thom class, and
  `thomClassOfModel_neg` that reversing the orientation negates it.
* `TauCeti.VectorBundleOrientation.exists_isThomClass`: an oriented real vector bundle has a Thom
  class with coefficients in any commutative ring, for a model fibre in any universe.
* `TauCeti.VectorBundleOrientation.singularCohomologyMap_fiberThomPairMap_thomClass`: the integral
  Thom class restricts on each fibre to the generator selected by the fibre orientation, read in
  any linear trivialization.
* `TauCeti.VectorBundleOrientation.eq_thomClass_iff`: this property characterizes it.
* `TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairOver_thomClass`: over a set on
  which a linear trivialization reads the orientation as a single orientation `ω` of the model
  fibre, the Thom class restricts to the pull-back of the generator selected by `ω` along the
  projection to the fibre.
* `TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairMapOfNeZero_thomClass_of_mapsTo`:
  over such a set, its pull-back along any map into the total space lying over the set is the
  pull-back of that generator along the fibre coordinate `x ↦ (e (f x)).2` of the map;
  `TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairMapOfNeZero_thomClass` is its
  special case for a section, with fibre coordinate `TauCeti.fiberCoord`.
* `TauCeti.VectorBundleOrientation.thomClass_neg`: reversing the orientation negates it.
* `TauCeti.VectorBundleOrientation.singularCohomologyMap_pullbackThomPairMap_thomClass`: it is
  natural under pullback of bundles.
* `TauCeti.VectorBundleOrientation.singularCohomologyMap_negThomPairMap_thomClass`: in odd rank,
  fibrewise negation carries it to the Thom class of the opposite orientation.
* `TauCeti.VectorBundleOrientation.isThomClass_thomClass`: it is a Thom class.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10, Lemma 10.3 and the proof of Theorem 10.4 (the Thom class of an oriented
  bundle, glued over finite trivializing covers and then over directed unions).
* A. Hatcher, *Algebraic Topology*, Section 4.D, Theorem 4D.10 and its proof.
-/

public section

noncomputable section

open Bundle CategoryTheory Filter Module Set
open scoped Topology

universe w v u

namespace Bundle.Trivialization

open TauCeti

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] (e e' : Trivialization F (π F E)) [e.IsLinear ℝ] [e'.IsLinear ℝ] {b : B}
  (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet)
  {K : Type*} [CommRing K] {R' M' : ModuleCat.{w} K} [Module.Projective K R']

variable {ι : Type*} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F)
  {o : Orientation ℝ (E b) ι}

variable {A : Type u} [Category.{v} A] [Limits.HasCoproducts.{w} A] [Abelian A] (R : A)

end Bundle.Trivialization

namespace TauCeti

section OrientedFiberGenerator

variable {K : Type w} [Ring K] {B : Type w} [TopologicalSpace B] {F : Type w}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] {ι : Type*} [Fintype ι]
  (ω : Orientation ℝ F ι)

variable (hι : Fintype.card ι = finrank ℝ F)
include hι

section Map

variable {B' : Type w} [TopologicalSpace B'] {E' : B' → Type w}
  [TopologicalSpace (TotalSpace F E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F E'] [VectorBundle ℝ F E']

end Map

omit hι

end OrientedFiberGenerator

end TauCeti

namespace TauCeti.VectorBundleOrientation

section ExistsThomClass

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {ι : Type*} [Fintype ι] {K : Type*} [CommRing K] {R' M' : ModuleCat.{w} K}
  [Module.Projective K R']

variable [VectorBundle ℝ F E]

section ThomClass

variable (o : VectorBundleOrientation F E ι) (hι : Fintype.card ι = finrank ℝ F)
  (ω : Orientation ℝ F ι) {K : Type*} [CommRing K] {R' M' : ModuleCat.{w} K}
  [Module.Projective K R']
  (g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R' K M'
    (finrank ℝ F))

variable {hι ω g}

end ThomClass

end ExistsThomClass

section ExistsThomClassOfModel

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] {ι : Type*} [Fintype ι]

end ExistsThomClassOfModel

section ThomClass

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ} (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)

/-- A class of `Hⁿ⁺¹(E, E₀; ℤ)` restricting on every fibre to the generator selected by the fibre
orientation, read in the trivialization at that point. -/
private theorem exists_thomClass :
    ∃ x : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1),
      ∀ b, TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ x =
        TopPair.singularCohomologyMap ((trivializationAt F E b).continuousLinearEquivAt ℝ b
          (FiberBundle.mem_baseSet_trivializationAt' b)).complZeroPairIso.hom (n + 1)
          (((trivializationAt F E b).mapOrientation (Fin (n + 1))
            (FiberBundle.mem_baseSet_trivializationAt' b) (o b)).localCohomologyClass hF) := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  refine (hF ▸ exists_singularCohomology_thomPair_fiber (F := F) (E := E)
    (R := ModuleCat.of ℤ (ULift.{w} ℤ)) (k := ℤ) (M := ModuleCat.of ℤ (ULift.{w} ℤ))) _
    fun c ↦ ?_
  -- Near `c` the fibre orientations read in the trivialization `e` at `c` are a single
  -- orientation `ω` of `F`; pull back the generator it selects along `e`.
  let e := trivializationAt F E c
  have hc : c ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' c
  obtain ⟨t, ht, hto, hct⟩ := eventually_nhds_iff.1 (o.eventually_mapOrientation_eq' c)
  obtain ⟨u, hu⟩ := e.exists_singularCohomology_thomPairOver_fiber ℝ (W := t ∩ e.baseSet)
    inter_subset_right ((e.mapOrientation (Fin (n + 1)) hc (o c)).localCohomologyClass hF)
  refine ⟨t ∩ e.baseSet, hto.inter e.open_baseSet, ⟨hct, hc⟩,
    ⟨e, inferInstance, inter_subset_right⟩, u, fun b hb ↦ ?_⟩
  have hω : e.mapOrientation (Fin (n + 1)) hb.2 (o b) = e.mapOrientation (Fin (n + 1)) hc (o c) :=
    ht b hb.1 hb.2
  rw [hu b hb, ← hω, Trivialization.mapOrientation_apply, Trivialization.mapOrientation_apply]
  exact Orientation.singularCohomologyMap_localCohomologyClass_map_eq (o b) _ _ hF hF

/-- **The integral Thom class of an oriented vector bundle.** For an orientation `o` of a real
vector bundle `E` over an arbitrary base, with model fibre `F` of dimension `n + 1`, this is the
class `U ∈ Hⁿ⁺¹(E, E₀; ℤ)` whose restriction to the fibre pair `(E_b, E_b ∖ {0})` over every
point `b` is the generator of `Hⁿ⁺¹(E_b, E_b ∖ {0}; ℤ)` selected by the orientation `o b`: the
pull-back, along any linear trivialization at `b`, of the generator of `Hⁿ⁺¹(F, F ∖ {0}; ℤ)`
selected by `o b` read in that trivialization
(`TauCeti.VectorBundleOrientation.singularCohomologyMap_fiberThomPairMap_thomClass`). This
property determines it (`TauCeti.VectorBundleOrientation.eq_thomClass_iff`). -/
def thomClass :
    (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1) :=
  (exists_thomClass o hF).choose

/-- The Thom class of an oriented bundle restricts on the fibre pair over every point `b` to the
generator of `Hⁿ⁺¹(E_b, E_b ∖ {0}; ℤ)` selected by the orientation of `E_b`, read in any linear
trivialization `e` at `b`. -/
theorem singularCohomologyMap_fiberThomPairMap_thomClass (e : Trivialization F (π F E))
    [e.IsLinear ℝ] {b : B} (hb : b ∈ e.baseSet) :
    TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ (o.thomClass hF) =
      TopPair.singularCohomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom
        (n + 1) ((e.mapOrientation (Fin (n + 1)) hb (o b)).localCohomologyClass hF) :=
  ((exists_thomClass o hF).choose_spec b).trans <| by
    rw [Trivialization.mapOrientation_apply, Trivialization.mapOrientation_apply]
    exact Orientation.singularCohomologyMap_localCohomologyClass_map_eq (o b) _ _ hF hF

/-- **Uniqueness of the Thom class.** A class of `Hⁿ⁺¹(E, E₀; ℤ)` is the Thom class of the oriented
bundle exactly when it restricts on every fibre to the generator selected by the fibre
orientation, read in a linear trivialization at that point. -/
theorem eq_thomClass_iff
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1)) :
    u = o.thomClass hF ↔ ∀ (e : Trivialization F (π F E)) [e.IsLinear ℝ] (b : B)
      (hb : b ∈ e.baseSet), TopPair.singularCohomologyMap (fiberThomPairMap F E b) _ u =
        TopPair.singularCohomologyMap (e.continuousLinearEquivAt ℝ b hb).complZeroPairIso.hom
          (n + 1) ((e.mapOrientation (Fin (n + 1)) hb (o b)).localCohomologyClass hF) := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  refine ⟨fun h e _ b hb ↦ h ▸ o.singularCohomologyMap_fiberThomPairMap_thomClass hF e hb,
    fun h ↦ (hF ▸ fun u v ↦ singularCohomology_thomPair_ext (F := F) (E := E)
      (R := ModuleCat.of ℤ (ULift.{w} ℤ)) (k := ℤ) (M := ModuleCat.of ℤ (ULift.{w} ℤ)) (x := u)
      (y := v)) u _ fun b ↦ ?_⟩
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) b
  rw [h _ b hb, o.singularCohomologyMap_fiberThomPairMap_thomClass hF _ hb]

/-- **The Thom class over an oriented trivializing set.** Over a set `W` inside the base set of a
linear trivialization `e` that reads the orientation of every fibre over `W` as the same
orientation `ω` of `F`, the Thom class restricts to the pull-back of the generator of
`Hⁿ⁺¹(F, F ∖ {0}; ℤ)` selected by `ω` along the projection `E|_W ≅ W × F → F`. -/
theorem singularCohomologyMap_thomPairOver_thomClass (e : Trivialization F (π F E))
    [e.IsLinear ℝ] {W : Set B} (hW : W ⊆ e.baseSet) {ω : Orientation ℝ F (Fin (n + 1))}
    (ho : ∀ b (hb : b ∈ W), e.mapOrientation (Fin (n + 1)) (hW hb) (o b) = ω) :
    TopPair.singularCohomologyMap
        (thomPairOverMap F E (subset_univ W) ≫ (thomPairOverUnivIso F E).hom) (n + 1)
        (o.thomClass hF) =
      TopPair.singularCohomologyMap ((e.thomPairOverIso ℝ hW).hom ≫ prodThomPairSnd W F) (n + 1)
        (ω.localCohomologyClass hF) := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  refine (hF ▸ fun u v ↦ e.singularCohomology_thomPairOver_ext hW
    (R' := ModuleCat.of ℤ (ULift.{w} ℤ)) (K := ℤ) (M' := ModuleCat.of ℤ (ULift.{w} ℤ)) (u := u)
    (v := v)) _ _ fun b hb ↦ ?_
  -- Structural step: on the left the fibre over `b` includes into the Thom pair of `E`, and on
  -- the right it is carried by `e` at `b` onto `(F, F ∖ {0})`.
  simp only [← TopPair.singularCohomologyMap_comp_apply,
    fiberThomPairOverMap_comp_thomPairOverMap_assoc,
    fiberThomPairOverMap_comp_thomPairOverUnivIso_hom,
    e.fiberThomPairOverMap_comp_thomPairOverIso_hom_assoc ℝ hW hb,
    prodThomPairFiberMap_comp_prodThomPairSnd, Category.comp_id]
  -- Mathematical step: the Thom class restricts on that fibre to the generator selected by the
  -- fibre orientation, which `e` reads as `ω`.
  rw [o.singularCohomologyMap_fiberThomPairMap_thomClass hF e (hW hb), ho b hb]

/-- **The Thom class pulled back along a map over an oriented trivializing set.** Let `e` be a
linear trivialization reading the orientation of every fibre over a set `W` inside its base set as
the same orientation `ω` of `F`, and let `f : X → E` be a continuous map into the part of `E` over
`W`, nonzero off a set `S ⊆ X`. The pull-back of the Thom class along `f`, as a map of pairs
`(X, X ∖ S) ⟶ (E, E₀)`, is the pull-back of the generator of `Hⁿ⁺¹(F, F ∖ {0}; ℤ)` selected by `ω`
along the fibre coordinate `σ x = (e (f x)).2` of `f`. -/
theorem singularCohomologyMap_thomPairMapOfNeZero_thomClass_of_mapsTo {X : Type w}
    [TopologicalSpace X] (f : C(X, TotalSpace F E)) (e : Trivialization F (π F E))
    [e.IsLinear ℝ] {W : Set B} (hW : W ⊆ e.baseSet) (hfW : ∀ x, (f x).proj ∈ W)
    {ω : Orientation ℝ F (Fin (n + 1))}
    (ho : ∀ b (hb : b ∈ W), e.mapOrientation (Fin (n + 1)) (hW hb) (o b) = ω) {S : Set X}
    (hS : ∀ x ∉ S, (f x).snd ≠ 0) (σ : C(X, F)) (hσ : ∀ x, σ x = (e (f x)).2) :
    TopPair.singularCohomologyMap (thomPairMapOfNeZero f hS) (n + 1) (o.thomClass hF) =
      TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (TopCat.ofHom σ)
          (mapsTo_compl_of_eq_trivialization_snd f hfW hS e hW hσ))
        (n + 1) (ω.localCohomologyClass hF) := by
  rw [← thomPairOverMapOfNeZero_comp f hfW hS, TopPair.singularCohomologyMap_comp_apply,
    o.singularCohomologyMap_thomPairOver_thomClass hF e hW ho,
    ← TopPair.singularCohomologyMap_comp_apply,
    thomPairOverMapOfNeZero_comp_thomPairOverIso f hfW hS e hW σ hσ]

/-- Reversing the orientation negates the Thom class. -/
@[simp]
theorem thomClass_neg : (-o).thomClass hF = -o.thomClass hF := by
  symm
  refine (eq_thomClass_iff (-o) hF _).2 fun e _ b hb ↦ ?_
  rw [map_neg, o.singularCohomologyMap_fiberThomPairMap_thomClass hF e hb, neg_apply,
    Trivialization.mapOrientation_neg, Orientation.localCohomologyClass_neg, map_neg]

/-- **Fibrewise negation in odd rank reverses the Thom class.** For an oriented bundle of odd rank
`n + 1`, pulling the Thom class back along `v ↦ -v` gives the Thom class of the opposite
orientation. -/
theorem singularCohomologyMap_negThomPairMap_thomClass (hn : Even n) :
    TopPair.singularCohomologyMap (negThomPairMap F E) (n + 1) (o.thomClass hF) =
      (-o).thomClass hF := by
  refine ((eq_thomClass_iff (-o) hF _).2 fun e _ b hb ↦ ?_)
  let t := e.continuousLinearEquivAt ℝ b hb
  rw [← TopPair.singularCohomologyMap_comp_apply, fiberThomPairMap_comp_negThomPairMap F E b t]
  simp only [TopPair.singularCohomologyMap_comp_apply]
  -- Restriction: on the fibre over `b`, the Thom class is the generator selected through `t`.
  rw [o.singularCohomologyMap_fiberThomPairMap_thomClass hF e hb]
  -- The inverse of `t` cancels against `t`.
  rw [← TopPair.singularCohomologyMap_comp_apply t.complZeroPairIso.inv, Iso.inv_hom_id,
    TopPair.singularCohomologyMap_id, ModuleCat.id_apply]
  have : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  have hneg : TopPair.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{w} ℤ)) (k := ℤ)
      (M := ModuleCat.of ℤ (ULift.{w} ℤ))
      (ContinuousLinearEquiv.neg ℝ : F ≃L[ℝ] F).complZeroPairIso.hom (n + 1) = -𝟙 _ :=
    singularCohomologyMap_neg_complZeroPairIso_hom _ _ _ (hF ▸ hn.add_one)
  rw [hneg]
  -- Sign cleanup: the generator selected by the opposite orientation is the negative one.
  simp [t, Trivialization.mapOrientation_neg, Orientation.localCohomologyClass_neg]

/-- **The Thom class of an oriented bundle is a Thom class**: transported to the degree
`finrank ℝ F = n + 1`, it restricts to a generator of the integral cohomology of every fibre
pair. -/
theorem isThomClass_thomClass :
    IsThomClass F E (hF ▸ o.thomClass hF :
      (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{w} ℤ)) (finrank ℝ F)) := by
  have := FiniteDimensional.of_finrank_eq_succ hF
  -- Transport along `finrank ℝ F = d` commutes with the fibre restrictions.
  have key {d : ℕ} (hd : finrank ℝ F = d)
      (x : (thomPair F E).singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{w} ℤ)) d)
      (hx : ∀ b, Submodule.span ℤ
        {(TopPair.singularCohomologyMap (fiberThomPairMap F E b) d x)} = ⊤) :
      IsThomClass F E (hd ▸ x : (thomPair F E).singularCohomology
        (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) (finrank ℝ F)) := by
    subst hd
    exact isThomClass_iff.2 ⟨inferInstance, hx⟩
  refine key hF _ fun b ↦ ?_
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) b
  rw [o.singularCohomologyMap_fiberThomPairMap_thomClass hF _ hb]
  -- An isomorphism of pairs induces a linear isomorphism in cohomology, carrying generators to
  -- generators.
  exact ((TopPair.singularCohomologyFunctor (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
    (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1)).mapIso
      ((trivializationAt F E b).continuousLinearEquivAt ℝ b hb).complZeroPairIso.op
    ).toLinearEquiv.span_singleton_apply_eq_top_iff.2 (Orientation.span_localCohomologyClass _ _)

end ThomClass

end TauCeti.VectorBundleOrientation
