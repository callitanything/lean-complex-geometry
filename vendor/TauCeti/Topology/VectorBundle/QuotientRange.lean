/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/QuotientRange.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Data.Bundle
public import Mathlib.Topology.Maps.OpenQuotient
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.QuotientRange

/-!
# Total spaces of quotients by varying operator ranges

For a family of linear operators `A x : E →L[R] F`, take the class of each ambient
vector in `F ⧸ (A x).range`. With the quotient topology on the total space, this
map is open whenever `x ↦ A x u` is continuous for every fixed `u`. No injectivity,
complement, or constant-rank assumption is needed for openness.

The scalars form a ring because Mathlib's `Submodule.hasQuotient` requires one
to define the fibre quotients, even when the ambient modules are additive groups.

On a domain with a fixed complementary parametrization `B`, the fibre equivalences
`ContinuousLinearMap.quotientRangeEquiv` assemble into a homeomorphism with the
product of the base and the complement. These are the topological local coordinates
for quotient bundles such as intrinsic normal bundles. The topology is supplied as
an explicit quotient-map hypothesis, so this construction preserves an existing
total-space topology rather than introducing a competing instance.

The openness argument uses saturation by translations, as in Mathlib's
`isOpenMap_quotient_mk'_add`. The coordinate construction uses
`ContinuousLinearMap.quotientRangeEquiv` and its representative formulas.
Reference: J. M. Lee, *Introduction to Smooth Manifolds*, second edition,
the normal-bundle construction preceding Theorem 6.24.
-/

public section

open Set Function Topology Bundle

namespace TauCeti

variable {R X E F G : Type*} [Ring R]
  [TopologicalSpace E] [AddCommGroup E] [Module R E]
  [TopologicalSpace F] [AddCommGroup F] [Module R F]

/-- Taking ambient representatives to their classes in the quotients by a family of ranges. -/
def rangeQuotientMap (A : X → E →L[R] F) :
    X × F → TotalSpace G (fun x => F ⧸ (A x).range) :=
  fun p => ⟨p.1, Submodule.Quotient.mk p.2⟩

@[simp]
theorem rangeQuotientMap_apply (A : X → E →L[R] F) (x : X) (v : F) :
    rangeQuotientMap (G := G) A (x, v) = ⟨x, Submodule.Quotient.mk v⟩ := (rfl)

/-- Every range-quotient class has an ambient representative with the same base point. -/
theorem rangeQuotientMap_surjective (A : X → E →L[R] F) :
    Surjective (rangeQuotientMap (G := G) A) := by
  rintro ⟨x, v⟩
  obtain ⟨w, rfl⟩ := (A x).range.mkQ_surjective v
  exact ⟨(x, w), rfl⟩

end TauCeti

namespace Topology.IsQuotientMap

open TauCeti

variable {R X E F G : Type*} [Ring R] [TopologicalSpace X]
  [TopologicalSpace E] [AddCommGroup E] [Module R E]
  [TopologicalSpace F] [AddCommGroup F] [Module R F] [ContinuousSub F]
  {A : X → E →L[R] F}
  [TopologicalSpace (TotalSpace G (fun x => F ⧸ (A x).range))]

end Topology.IsQuotientMap

namespace TauCeti

variable {R X E F G : Type*} [Ring R] [TopologicalSpace X]
  [TopologicalSpace E] [AddCommGroup E] [Module R E]
  [TopologicalSpace F] [AddCommGroup F] [Module R F] [ContinuousAdd F]
  [TopologicalSpace G] [AddCommGroup G] [Module R G]
  (A : X → E →L[R] F) (B : G →L[R] F)
  [TopologicalSpace (TotalSpace G (fun x => F ⧸ (A x).range))]

/-- A common complement identifies the total range-quotient space with a product.
Continuity of the complementary coordinate is tested on ambient representatives. -/
noncomputable def rangeQuotientHomeomorph
    (h : ∀ x, ((A x).coprod B).IsInvertible)
    (hq : IsQuotientMap (rangeQuotientMap (G := G) A))
    (hc : Continuous (fun p : X × F => (A p.1).quotientRangeCoordinate B p.2)) :
    TotalSpace G (fun x => F ⧸ (A x).range) ≃ₜ X × G where
  toFun p := (p.proj, (A p.proj).quotientRangeEquiv B (h p.proj) p.snd)
  invFun p := ⟨p.1, Submodule.Quotient.mk (B p.2)⟩
  left_inv p := by
    have hi := ((A p.proj).quotientRangeEquiv B (h p.proj)).symm_apply_apply p.snd
    rw [ContinuousLinearMap.quotientRangeEquiv_symm_apply] at hi
    exact congrArg (TotalSpace.mk p.proj) hi
  right_inv p := by simp [ContinuousLinearMap.quotientRangeCoordinate_apply_right (h p.1)]
  continuous_toFun := hq.continuous_iff.mpr (by
    dsimp only [Function.comp_def, rangeQuotientMap]
    exact (continuous_fst.prodMk hc).congr fun p =>
      congrArg (Prod.mk p.1)
        (ContinuousLinearMap.quotientRangeEquiv_apply_mk (h p.1) p.2).symm)
  continuous_invFun := hq.continuous.comp (continuous_fst.prodMk
    (B.continuous.comp continuous_snd))

/-- Complementary coordinates of a quotient class, with the base point retained. -/
@[simp]
theorem rangeQuotientHomeomorph_apply
    (h : ∀ x, ((A x).coprod B).IsInvertible)
    (hq : IsQuotientMap (rangeQuotientMap (G := G) A))
    (hc : Continuous (fun p : X × F => (A p.1).quotientRangeCoordinate B p.2))
    (p : TotalSpace G (fun x => F ⧸ (A x).range)) :
    rangeQuotientHomeomorph A B h hq hc p =
      (p.proj, (A p.proj).quotientRangeEquiv B (h p.proj) p.snd) := (rfl)

/-- Inverse total-space coordinates take the class of the complementary representative. -/
@[simp]
theorem rangeQuotientHomeomorph_symm_apply
    (h : ∀ x, ((A x).coprod B).IsInvertible)
    (hq : IsQuotientMap (rangeQuotientMap (G := G) A))
    (hc : Continuous (fun p : X × F => (A p.1).quotientRangeCoordinate B p.2))
    (p : X × G) :
    (rangeQuotientHomeomorph A B h hq hc).symm p =
      ⟨p.1, Submodule.Quotient.mk (B p.2)⟩ := (rfl)

end TauCeti
