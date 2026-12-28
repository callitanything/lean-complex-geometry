/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/Thom/FiberwiseEquiv.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
import Mathlib.Analysis.Convex.PartitionOfUnity
import TauCeti.Topology.VectorBundle.Smul

/-!
# Thom pairs and Euler classes under fibrewise isomorphisms

Let `E' → B'` and `E → B` be real vector bundles, `g : B' → B` a continuous map, and
`φ b' : E'_{b'} ≃ E_{g b'}` a family of continuous linear equivalences of fibres whose total-space
map `v ↦ (g (π v), φ (π v) v)` is continuous: a bundle map covering `g` which is an isomorphism on
every fibre. Being linear and injective on the fibres, it carries nonzero vectors to nonzero
vectors, so it is a map of Thom pairs `(E', E'₀) ⟶ (E, E₀)` (`TauCeti.thomPairMapOfFiberwise`).
On the fibre over `b'` it is the isomorphism of fibre pairs induced by `φ b'`
(`TauCeti.fiberThomPairMap_comp_thomPairMapOfFiberwise`), it covers `g`
(`TauCeti.thomPairMapOfFiberwise_fst_comp_thomPairProj`), and it carries the zero section over
`g` to the zero section (`TauCeti.zeroSectionHom_comp_thomPairMapOfFiberwise_fst`). Composed with
the map of pairs `(X, X ∖ S) ⟶ (E', E'₀)` of a map `f` nonzero off `S`, it is the map of pairs of
`φ ∘ f` (`TauCeti.thomPairMapOfNeZero_comp_thomPairMapOfFiberwise_of_comp_eq`). Over the identity
of the base, when the total-space map of the inverses `(φ b)⁻¹` is continuous as well, the two maps
of Thom pairs are mutually inverse
(`TauCeti.thomPairMapOfFiberwise_comp_thomPairMapOfFiberwise_symm`,
`TauCeti.thomPairMapOfFiberwise_symm_comp_thomPairMapOfFiberwise`), so they form an isomorphism of
Thom pairs `(E', E'₀) ≅ (E, E₀)` (`TauCeti.thomPairIsoOfFiberwise`).

If `φ` carries a function `ρ'` on `E'` to a function `ρ` on `E`, `ρ (φ v) = ρ' v`, it maps the
disc-sphere pair `(D_{ρ'}(E'), S_{ρ'}(E'))` into `(D_ρ(E), S_ρ(E))`
(`TauCeti.gaugeDiscSpherePairMapOfFiberwise`). For fibre gauges `ρ` and `ρ'`, followed by the
inclusion of `(D_ρ(E), S_ρ(E))` into the Thom pair, this is the inclusion for `E'` followed by the
map of Thom pairs (`TauCeti.gaugeDiscSpherePairMapOfFiberwise_comp_gaugeDiscSpherePairMap`).
Since the inclusions are isomorphisms on homology, the map of disc-sphere pairs acts on homology as
`ι'_* ≫ φ_* ≫ ι_*⁻¹` (`TauCeti.singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise`).
Over the identity of the base, when `φ⁻¹` carries `ρ` back to `ρ'`, the maps of disc-sphere pairs
of `φ` and of its inverses are mutually inverse
(`TauCeti.gaugeDiscSpherePairMapOfFiberwise_comp_gaugeDiscSpherePairMapOfFiberwise_symm`,
`TauCeti.gaugeDiscSpherePairMapOfFiberwise_symm_comp_gaugeDiscSpherePairMapOfFiberwise`), so they
form an isomorphism of disc-sphere pairs (`TauCeti.gaugeDiscSpherePairIsoOfFiberwise`).

Hence it pulls Thom classes of `E` back to Thom classes of `E'`
(`TauCeti.IsThomClass.thomPairMapOfFiberwise`), and it intertwines the Euler class maps
`Hⁿ(E, E₀) ⟶ Hⁿ(B)` and `Hⁿ(E', E'₀) ⟶ Hⁿ(B')` with pullback along `g`
(`TauCeti.eulerClass_thomPairMapOfFiberwise`). Over the identity of the base, for an isomorphism of
vector bundles over `B`, the Euler class of the pulled-back class is the Euler class of the
original one (`TauCeti.eulerClass_thomPairMapOfFiberwise_id`).

The pullback map of Thom pairs (`TauCeti.pullbackThomPairMap`) is the case where every `φ b'` is
the identity of `E_{g b'}` (`TauCeti.thomPairMapOfFiberwise_refl_eq_pullbackThomPairMap`). The
oriented statements, for the integral Thom and Euler classes of oriented bundles, are in
`TauCeti.Topology.VectorBundle.Orientation.FiberwiseEquiv`.

A fibrewise automorphism `A` of `E` over the identity need not preserve a fibre gauge `ρ`. If
instead a self-map `σ` of `(D_ρ(E), S_ρ(E))` sends `v` to `c v • A v` in the fibre of `v`, with
`c v > 0` on `S_ρ(E)`, then `σ` acts on homology as `A` acts on the Thom pair: the inclusion
`ι : (D_ρ(E), S_ρ(E)) ⟶ (E, E₀)` gives `σ_* ≫ ι_* = ι_* ≫ A_*`
(`TauCeti.singularHomologyMap_comp_gaugeDiscSpherePairMap_of_pos_smul`), so
`σ_* = ι_* ≫ A_* ≫ ι_*⁻¹` (`TauCeti.gaugeDiscSpherePair_singularHomologyMap_eq_of_pos_smul`),
and dually `σ^* = (ι^*)⁻¹ ≫ A^* ≫ ι^*`
(`TauCeti.gaugeDiscSpherePair_singularCohomologyMap_eq_of_pos_smul`).

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §3 (bundle maps) and §9, Property 9.1 (naturality of the Euler class under
  orientation-preserving bundle maps).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Module

universe w v u

namespace TauCeti

section Map

variable {B : Type w} [TopologicalSpace B] {F : Type*} {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] {B' : Type w} [TopologicalSpace B'] {F' : Type*}
  {E' : B' → Type w} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] {g : C(B', B)}
  {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}

/-- **The map of Thom pairs of a fibrewise isomorphism.** A family of continuous linear
equivalences `φ b' : E'_{b'} ≃ E_{g b'}` over a continuous map `g : B' → B`, whose total-space map
`v ↦ (g (π v), φ (π v) v)` is continuous, as a map `(E', E'₀) ⟶ (E, E₀)` of Thom pairs: a linear
equivalence carries nonzero vectors to nonzero vectors. -/
def thomPairMapOfFiberwise
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd)) :
    thomPair F' E' ⟶ thomPair F E :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨_, hφ⟩) fun v hv ↦
    mem_zeroSectionCompl.2 ((φ v.proj).map_ne_zero_iff.2 (mem_zeroSectionCompl.1 hv))

@[simp]
theorem thomPairMapOfFiberwise_fst_apply
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
    (v : TotalSpace F' E') :
    TopPair.Hom.fst (thomPairMapOfFiberwise hφ) v = TotalSpace.mk' F (g v.proj) (φ v.proj v.snd) :=
  TopPair.ofSubsetMap_fst_apply (X := TopCat.of (TotalSpace F' E')) _ _ v

/-- Composing `thomPairMapOfNeZero f` with the map of Thom pairs of a fibrewise isomorphism `φ`
gives `thomPairMapOfNeZero` of any map equal to `φ ∘ f`. -/
theorem thomPairMapOfNeZero_comp_thomPairMapOfFiberwise_of_comp_eq {X : Type w}
    [TopologicalSpace X] (f : C(X, TotalSpace F' E')) {S : Set X} (h : ∀ x ∉ S, (f x).snd ≠ 0)
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
    {f' : C(X, TotalSpace F E)} (hf : (⟨_, hφ⟩ : C(TotalSpace F' E', TotalSpace F E)).comp f = f')
    (h' : ∀ x ∉ S, (f' x).snd ≠ 0) :
    thomPairMapOfNeZero f h ≫ thomPairMapOfFiberwise hφ = thomPairMapOfNeZero f' h' := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ ?_)
  simp only [TopPair.Hom.fst_comp, CategoryTheory.comp_apply]
  refine ((thomPairMapOfFiberwise_fst_apply _ _).trans ?_).trans
    (thomPairMapOfNeZero_fst_apply _ _ x).symm
  rw [thomPairMapOfNeZero_fst_apply f h x]
  exact DFunLike.congr_fun hf x

variable [TopologicalSpace F] [TopologicalSpace F'] [FiberBundle F E] [FiberBundle F' E']

/-- On the fibre over `b'`, the map of Thom pairs of a fibrewise isomorphism `φ` is the isomorphism
of fibre pairs `(E'_{b'}, E'_{b'} ∖ {0}) ≅ (E_{g b'}, E_{g b'} ∖ {0})` induced by `φ b'`. -/
theorem fiberThomPairMap_comp_thomPairMapOfFiberwise
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
    (b' : B') :
    fiberThomPairMap F' E' b' ≫ thomPairMapOfFiberwise hφ =
      (φ b').complZeroPairIso.hom ≫ fiberThomPairMap F E (g b') := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun (x : E' b') ↦ ?_)
  -- Both sides send `x : E'_{b'}` to `(g b', φ b' x)`. The carriers of the pairs agree with the
  -- fibres and the total spaces only up to unfolding, so first split each composite into its
  -- evaluations.
  change TopPair.Hom.fst (thomPairMapOfFiberwise hφ)
      (TopPair.Hom.fst (fiberThomPairMap F' E' b') x) =
    TopPair.Hom.fst (fiberThomPairMap F E (g b')) (TopPair.Hom.fst (φ b').complZeroPairIso.hom x)
  simp only [fiberThomPairMap_fst_apply, thomPairMapOfFiberwise_fst_apply,
    ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply]

end Map

section Pullback

variable {B : Type w} [TopologicalSpace B] {F : Type*} {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] {B' : Type w} [TopologicalSpace B']

end Pullback

section Iso

variable {B : Type w} [TopologicalSpace B] {F : Type*} {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] {F' : Type*} {E' : B → Type w}
  [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] {φ : ∀ b, E' b ≃L[ℝ] E b}

end Iso

section DiscSpherePair

variable {B : Type w} {F : Type*} {E : B → Type w} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  {B' : Type w} {F' : Type*} {E' : B' → Type w} [∀ b, AddCommGroup (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [TopologicalSpace (TotalSpace F' E')]
  [TopologicalSpace B] [TopologicalSpace B'] {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}
  (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
  {ρ : TotalSpace F E → ℝ} {ρ' : TotalSpace F' E' → ℝ}
  (hρ : ∀ v : TotalSpace F' E', ρ (TotalSpace.mk' F (g v.proj) (φ v.proj v.snd)) = ρ' v)

end DiscSpherePair

section DiscSpherePairHomology

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {B' : Type w} [TopologicalSpace B'] {F' : Type*} {E' : B' → Type w} [∀ b, AddCommGroup (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [TopologicalSpace (TotalSpace F' E')]
  {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}
  (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
  {ρ : TotalSpace F E → ℝ} {ρ' : TotalSpace F' E' → ℝ}
  (hρ : ∀ v : TotalSpace F' E', ρ (TotalSpace.mk' F (g v.proj) (φ v.proj v.snd)) = ρ' v)

end DiscSpherePairHomology

section PosSmul

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ρ : TotalSpace F E → ℝ} (hρ : IsFiberGauge ρ) {A : ∀ b, E b ≃L[ℝ] E b}
  (hA : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F v.proj (A v.proj v.snd))
  {σ : gaugeDiscSpherePair ρ ⟶ gaugeDiscSpherePair ρ} {c : gaugeDiscBundle ρ → ℝ}
  (hσ : ∀ v, (TopPair.Hom.fst σ v).val =
    TotalSpace.mk' F v.val.proj (c v • A v.val.proj v.val.snd))
  (hc : ∀ v : (gaugeDiscSpherePair ρ).snd, 0 < c ((gaugeDiscSpherePair ρ).map v))
include hσ hc

end PosSmul

section DiscSpherePairIso

variable {B : Type w} [TopologicalSpace B] {F : Type*} {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] {F' : Type*} {E' : B → Type w}
  [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] {φ : ∀ b, E' b ≃L[ℝ] E b}
  {ρ : TotalSpace F E → ℝ} {ρ' : TotalSpace F' E' → ℝ}

end DiscSpherePairIso

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C}
  {k : Type*} [Ring k] [Linear k C] {M : C}

section ThomClass

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {B' : Type w}
  [TopologicalSpace B'] {E' : B' → Type w} [TopologicalSpace (TotalSpace F E')]
  [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)]
  [FiberBundle F E'] {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}

end ThomClass

section EulerClass

variable {B : Type w} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {B' : Type w} [TopologicalSpace B'] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : B' → Type w} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']

/-- A fibrewise isomorphism `φ` over `g` carries the zero section of `E'` to the zero section of
`E` over `g`, since every `φ b'` is linear. -/
theorem zeroSectionHom_comp_thomPairMapOfFiberwise_fst {g : C(B', B)}
    {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd)) :
    zeroSectionHom F' E' ≫ TopPair.Hom.fst (thomPairMapOfFiberwise hφ) =
      TopCat.ofHom g ≫ zeroSectionHom F E :=
  TopCat.ext fun b' ↦ by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, zeroSectionHom_apply,
      zeroSectionHom_apply, thomPairMapOfFiberwise_fst_apply]
    exact congrArg (TotalSpace.mk' F (g b')) (map_zero (φ b'))

/-- **Naturality of the Euler class under fibrewise isomorphisms.** For a fibrewise isomorphism
`E'_{b'} ≃ E_{g b'}` over `g : B' → B`, pulling a relative class back along the map of Thom pairs
and then taking its Euler class gives the pull-back along `g` of its Euler class. -/
theorem eulerClass_thomPairMapOfFiberwise {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))
    (n : ℕ) :
    TopPair.singularCohomologyMap (thomPairMapOfFiberwise hφ) n ≫ eulerClass R k M F' E' n =
      eulerClass R k M F E n ≫ TopCat.singularCohomologyMap (TopCat.ofHom g) n :=
  eulerClass_naturality F E _ _ (zeroSectionHom_comp_thomPairMapOfFiberwise_fst hφ) n

end EulerClass

end TauCeti
