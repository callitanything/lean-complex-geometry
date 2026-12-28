/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/Orientation/Complex/FiberwiseEquiv.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.FiberwiseEquiv

/-!
# The Euler class of a complex vector bundle under complex- and conjugate-linear isomorphisms

Let `E → B` and `E' → B'` be complex vector bundles of complex rank `r + 1`, with model fibres
`F` and `F'` (which may differ), and let `φ b' : E'_{b'} ≃ E_{g b'}` be a fibrewise isomorphism over
a continuous map `g : B' → B`, continuous on total spaces.

* If every `φ b'` is complex linear, it carries the canonical orientation of `E'_{b'}` to that of
  `E_{g b'}` (`TauCeti.VectorBundleOrientation.map_complex`), so the Euler class of `E'` is the
  pull-back of that of `E` (`TauCeti.complexEulerClass_eq_singularCohomologyMap_of_fiberwise`).
  Over the identity of the base, **isomorphic complex vector bundles have the same Euler class**
  (`TauCeti.complexEulerClass_eq_of_fiberwise`).
* If every `φ b'` is conjugate linear, it multiplies the canonical orientation by `(-1) ^ (r + 1)`
  (`TauCeti.VectorBundleOrientation.map_restrictScalarsₛₗ_complex`: it reverses one real direction
  in each complex line), so the Euler class acquires the sign `(-1) ^ (r + 1)`
  (`TauCeti.complexEulerClass_eq_neg_one_pow_smul_singularCohomologyMap_of_conjugateFiberwise`,
  `TauCeti.complexEulerClass_eq_neg_one_pow_smul_of_conjugateFiberwise`). In rank one this is
  `e(conj L) = -e(L)` for the conjugate `conj L` of a complex line bundle `L`
  (`TauCeti.complexEulerClass_eq_neg_of_finrank_eq_one_of_conjugateFiberwise`).

The conjugate-linear statements are phrased for an abstract fibrewise conjugate-linear isomorphism
`E'_{b} ≃L⋆[ℂ] E_{b}`, with no relation required between the model fibres of `E'` and `E` beyond
their dimension, so they apply to any model of the conjugate bundle, for instance one whose fibres
are the conjugate spaces of the fibres of `E` with the identity as conjugate-linear isomorphism.

## Main results

* `TauCeti.complexEulerClass_eq_of_fiberwise`: isomorphic complex vector bundles have the same Euler
  class.
* `TauCeti.complexEulerClass_eq_neg_one_pow_smul_of_conjugateFiberwise`: a conjugate-linear
  isomorphism `E' ≅ E` gives `e(E') = (-1) ^ (r + 1) • e(E)`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9, Property 9.1 (naturality of the Euler class under orientation-preserving
  bundle maps), §14, Lemma 14.9 (the conjugate bundle and its Chern classes).
-/

public section

noncomputable section

open Bundle Module

universe w

namespace TauCeti

/-! ### The Euler class under fibrewise isomorphisms -/

variable {B : Type w} [TopologicalSpace B] {B' : Type w} [TopologicalSpace B']
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
  {r : ℕ}

local instance instVectorBundleRealComplexEulerClassFiberwise : VectorBundle ℝ F E :=
  VectorBundle.restrictScalars ℝ ℂ F E

/-- The canonical orientation reindexed by `Fin (2r + 2)`, as in `complexEulerClass_def`. -/
private abbrev complexFin (hF : finrank ℂ F = r + 1) (E : B → Type w)
    [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] :
    letI : VectorBundle ℝ F E := VectorBundle.restrictScalars ℝ ℂ F E
    VectorBundleOrientation F E (Fin (2 * r + 1 + 1)) :=
  letI : VectorBundle ℝ F E := VectorBundle.restrictScalars ℝ ℂ F E
  VectorBundleOrientation.reindex (finCongr (by omega)) (VectorBundleOrientation.complex F E)

variable (hF : finrank ℂ F = r + 1)

section BaseMap

variable {F' : Type w} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F']
  [IsScalarTower ℝ ℂ F'] [FiniteDimensional ℂ F']
  {E' : B' → Type w} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommGroup (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, Module ℂ (E' b)] [∀ b, IsScalarTower ℝ ℂ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℂ F' E']
  (hF' : finrank ℂ F' = r + 1)

local instance instVectorBundleRealComplexEulerClassFiberwise' : VectorBundle ℝ F' E' :=
  VectorBundle.restrictScalars ℝ ℂ F' E'

/-- A complex-linear isomorphism `E'_{b'} ≃ E_b` of fibres, as a real-linear one, carries the
canonical orientation of `E'_{b'}`, reindexed by `Fin (2r + 2)` as in `complexEulerClass_def`, to
that of `E_b`. -/
theorem VectorBundleOrientation.map_reindex_complex {b' : B'} {b : B} (φ : E' b' ≃L[ℂ] E b) :
    Orientation.map (Fin (2 * r + 1 + 1)) (φ.restrictScalars' ℝ).toLinearEquiv
        (VectorBundleOrientation.reindex (finCongr (by omega))
          (VectorBundleOrientation.complex F' E') b') =
      VectorBundleOrientation.reindex (finCongr (by omega))
        (VectorBundleOrientation.complex F E) b := by
  rw [ContinuousLinearEquiv.restrictScalars'_toLinearEquiv, VectorBundleOrientation.reindex_apply,
    VectorBundleOrientation.reindex_apply, Orientation.map_reindex]
  refine (congrArg _ (VectorBundleOrientation.map_complex (F := F) (E := E) (F' := F') (E' := E')
    φ.toLinearEquiv)).trans ?_
  rw [← Orientation.reindex_trans]
  exact congrArg (Orientation.reindex ℝ _ · _) (Equiv.ext fun _ ↦ by simp)

/-- **Naturality of the Euler class of a complex vector bundle under complex-linear bundle maps.**
For a fibrewise complex-linear isomorphism `φ b' : E'_{b'} ≃ E_{g b'}` over a continuous map
`g : B' → B`, continuous on total spaces, the Euler class of `E'` is the pull-back along `g` of the
Euler class of `E`. -/
theorem complexEulerClass_eq_singularCohomologyMap_of_fiberwise {g : C(B', B)}
    {φ : ∀ b', E' b' ≃L[ℂ] E (g b')}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (g v.proj) (φ v.proj v.snd)) :
    complexEulerClass F' E' hF' =
      TopCat.singularCohomologyMap (TopCat.ofHom g) (2 * r + 2) (complexEulerClass F E hF) := by
  rw [complexEulerClass_def, complexEulerClass_def]
  refine (complexFin hF E).eulerClass_eq_singularCohomologyMap_of_fiberwise _ (complexFin hF' E')
    _ (φ := fun b' ↦ (φ b').restrictScalars' ℝ)
    (by simpa only [ContinuousLinearEquiv.coe_restrictScalars'] using hφ) fun b' ↦
      VectorBundleOrientation.map_reindex_complex hF hF' (φ b')

end BaseMap

section Isomorphism

variable {F' : Type w} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F']
  [IsScalarTower ℝ ℂ F'] [FiniteDimensional ℂ F']
  {E' : B → Type w} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommGroup (E' b)]
  [∀ b, Module ℝ (E' b)] [∀ b, Module ℂ (E' b)] [∀ b, IsScalarTower ℝ ℂ (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] [VectorBundle ℂ F' E']
  (hF' : finrank ℂ F' = r + 1)

/-- **Isomorphic complex vector bundles have the same Euler class.** For a fibrewise complex-linear
isomorphism `φ b : E'_b ≃ E_b` over the same base, continuous on total spaces, the Euler classes of
`E'` and `E` agree. -/
theorem complexEulerClass_eq_of_fiberwise {φ : ∀ b, E' b ≃L[ℂ] E b}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.snd)) :
    complexEulerClass F' E' hF' = complexEulerClass F E hF :=
  (complexEulerClass_eq_singularCohomologyMap_of_fiberwise hF hF' (g := ContinuousMap.id B)
    hφ).trans (CategoryTheory.ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ _) _)

end Isomorphism

end TauCeti
