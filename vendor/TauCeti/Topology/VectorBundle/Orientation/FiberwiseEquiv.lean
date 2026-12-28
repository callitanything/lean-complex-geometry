/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/Orientation/FiberwiseEquiv.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv
public import TauCeti.Topology.VectorBundle.Hom

/-!
# Thom and Euler classes of isomorphic oriented bundles

Let `E' → B'` and `E → B` be real vector bundles of rank `n + 1`, with model fibres `F'` and `F`
and orientations `o'` and `o`, and let `φ b' : E'_{b'} ≃ E_{g b'}` be a fibrewise isomorphism over a
continuous map `g : B' → B` (with continuous total-space map). If `φ` is orientation preserving,
that is, `φ b'` carries `o' b'` to `o (g b')` for every `b'`, then the map of Thom pairs
`(E', E'₀) ⟶ (E, E₀)` of `φ` (`TauCeti.thomPairMapOfFiberwise`) pulls the integral Thom class of
`(E, o)` back to the Thom class of `(E', o')`
(`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairMapOfFiberwise_thomClass`), and the
Euler class of `(E', o')` is the pull-back along `g` of the Euler class of `(E, o)`
(`TauCeti.VectorBundleOrientation.eulerClass_eq_singularCohomologyMap_of_fiberwise`). If `φ` is
orientation reversing, carrying every `o' b'` to `-o (g b')`, both acquire a sign.

Over the identity of the base this says that **isomorphic oriented bundles have the same Euler
class** (`TauCeti.VectorBundleOrientation.eulerClass_eq_of_fiberwise`), and the opposite one when
the isomorphism reverses the orientations
(`TauCeti.VectorBundleOrientation.eulerClass_eq_neg_of_fiberwise`).

Every fibrewise isomorphism `φ` is orientation preserving for the orientation `φ^* o` of `E'`
transported from `o` (`TauCeti.VectorBundleOrientation.comap`), so with that orientation the
statements need no hypothesis on `φ`: the map of Thom pairs of `φ` pulls the Thom class of `(E, o)`
back to that of `(E', φ^* o)`
(`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairMapOfFiberwise_thomClass_comap`),
and `e(E', φ^* o) = g^* e(E, o)` (`TauCeti.VectorBundleOrientation.eulerClass_comap`), which over
the identity of the base reads `e(E', φ^* o) = e(E, o)`
(`TauCeti.VectorBundleOrientation.eulerClass_comap_id`).

The proof compares fibre restrictions: on the fibre over `b'` the pulled-back class is the
generator selected by `o (g b')`, pulled back along `φ b'` followed by a linear trivialization at
`g b'`, and the generator selected by an orientation does not depend on the linear isomorphism with
the model fibre used to read it (`Orientation.singularCohomologyMap_localCohomologyClass_map_eq`).
The characterization `TauCeti.VectorBundleOrientation.eq_thomClass_iff` then identifies it with the
Thom class of `o'`.

The same holds, in every rank and with arbitrary coefficients, for the Thom class
`TauCeti.VectorBundleOrientation.thomClassOfModel` normalized by an orientation `ω` and a class
`c ∈ Hʳ(F, F ∖ {0})` of the common model fibre `F` of `E` and `E'`: an orientation-preserving `φ`
pulls the class of `o` back to the class of `o'`
(`TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairMapOfFiberwise_thomClassOfModel`),
and an orientation-reversing one to its negative (in the same namespace,
`singularCohomologyMap_thomPairMapOfFiberwise_thomClassOfModel_of_map_eq_neg`).
Here the fibre over `b'` is read along `φ b'` followed by a trivialization of `E` at `g b'`, which
differs from a trivialization of `E'` at `b'` by an automorphism of `F` acting on `c` by the sign of
its determinant
(`ContinuousLinearEquiv.singularCohomologyMap_complZeroPairIso_hom_eq_sign_det_smul`).

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9, Property 9.1 (naturality of the Euler class under orientation-preserving
  bundle maps) and Property 9.4 (orientation reversal).
-/

public section

noncomputable section

open Bundle CategoryTheory Module

universe w

namespace TauCeti.VectorBundleOrientation

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ} (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)

section BaseMap

variable {B' : Type w} [TopologicalSpace B'] {F' : Type w} [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {E' : B' → Type w} [TopologicalSpace (TotalSpace F' E')]
  [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)]
  [FiberBundle F' E'] [VectorBundle ℝ F' E']
  (o' : VectorBundleOrientation F' E' (Fin (n + 1))) (hF' : finrank ℝ F' = n + 1) {g : C(B', B)}
  {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}
  (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))

include hφ

/-- **Naturality of the Thom class under orientation-preserving bundle maps.** For a fibrewise
isomorphism `φ b' : E'_{b'} ≃ E_{g b'}` over `g` carrying the orientation `o' b'` to `o (g b')` for
every `b'`, the map of Thom pairs of `φ` pulls the Thom class of `(E, o)` back to the Thom class of
`(E', o')`. -/
theorem singularCohomologyMap_thomPairMapOfFiberwise_thomClass
    (ho : ∀ b', Orientation.map (Fin (n + 1)) (φ b').toLinearEquiv (o' b') = o (g b')) :
    TopPair.singularCohomologyMap (thomPairMapOfFiberwise hφ) (n + 1) (o.thomClass hF) =
      o'.thomClass hF' := by
  refine (eq_thomClass_iff o' hF' _).2 fun e' _ b' hb' ↦ ?_
  -- On the fibre over `b'`, the pulled-back class is the generator selected by `o (g b')`, pulled
  -- back along `φ b'` followed by the preferred trivialization at `g b'`.
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) (g b')
  rw [← TopPair.singularCohomologyMap_comp_apply, fiberThomPairMap_comp_thomPairMapOfFiberwise,
    TopPair.singularCohomologyMap_comp_apply,
    o.singularCohomologyMap_fiberThomPairMap_thomClass hF _ hb,
    ← TopPair.singularCohomologyMap_comp_apply, ← Iso.trans_hom,
    ← ContinuousLinearEquiv.complZeroPairIso_trans, Trivialization.mapOrientation_apply,
    Trivialization.mapOrientation_apply, ← ho, ← Orientation.map_trans]
  -- The generator selected by `o' b'` does not depend on the linear isomorphism `E'_{b'} ≃ F`
  -- used to read it.
  exact Orientation.singularCohomologyMap_localCohomologyClass_map_eq (o' b') _ _ hF hF'

/-- **Naturality of the Euler class under orientation-preserving bundle maps.** For a fibrewise
isomorphism `φ b' : E'_{b'} ≃ E_{g b'}` over `g` carrying the orientation `o' b'` to `o (g b')` for
every `b'`, the Euler class of `(E', o')` is the pull-back along `g` of the Euler class of
`(E, o)`. -/
theorem eulerClass_eq_singularCohomologyMap_of_fiberwise
    (ho : ∀ b', Orientation.map (Fin (n + 1)) (φ b').toLinearEquiv (o' b') = o (g b')) :
    o'.eulerClass hF' =
      TopCat.singularCohomologyMap (TopCat.ofHom g) (n + 1) (o.eulerClass hF) := by
  rw [eulerClass_def, eulerClass_def,
    ← o.singularCohomologyMap_thomPairMapOfFiberwise_thomClass hF o' hF' hφ ho]
  exact ConcreteCategory.congr_hom (eulerClass_thomPairMapOfFiberwise hφ (n + 1)) (o.thomClass hF)

end BaseMap

section Isomorphism

variable {F' : Type w} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E' : B → Type w}
  [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  (o' : VectorBundleOrientation F' E' (Fin (n + 1))) (hF' : finrank ℝ F' = n + 1)
  {φ : ∀ b, E' b ≃L[ℝ] E b}
  (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd))

include hφ

/-- **Isomorphic oriented bundles have the same Euler class.** For an isomorphism of real vector
bundles `φ b : E'_b ≃ E_b` over the same base carrying the orientation `o' b` to `o b` for every
`b`, the Euler classes of `(E', o')` and `(E, o)` agree. -/
theorem eulerClass_eq_of_fiberwise
    (ho : ∀ b, Orientation.map (Fin (n + 1)) (φ b).toLinearEquiv (o' b) = o b) :
    o'.eulerClass hF' = o.eulerClass hF :=
  (o.eulerClass_eq_singularCohomologyMap_of_fiberwise hF o' hF' (g := ContinuousMap.id B) hφ
    ho).trans
    (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ (n + 1)) _)

end Isomorphism

section ThomClassOfModel

variable [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F)
  {B' : Type w} [TopologicalSpace B'] {E' : B' → Type w} [TopologicalSpace (TotalSpace F E')]
  [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)]
  [FiberBundle F E'] [VectorBundle ℝ F E'] (o : VectorBundleOrientation F E ι)
  (o' : VectorBundleOrientation F E' ι) (ω : Orientation ℝ F ι) {K : Type*} [CommRing K]
  {R' M' : ModuleCat.{w} K} [Module.Projective K R']
  (c : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology R' K M'
    (finrank ℝ F))
  {g : C(B', B)} {φ : ∀ b', E' b' ≃L[ℝ] E (g b')}
  (hφ : Continuous fun v : TotalSpace F E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd))

include hφ

end ThomClassOfModel

end TauCeti.VectorBundleOrientation
