/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/LocalDiffeomorph/OpenSubset.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
-- Access the body of `IsLocalDiffeomorphAt` to destructure and construct its witness.
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Partial diffeomorphisms and open subsets

Mathlib's `OpenPartialHomeomorph.restrOpen` shrinks the source of an open partial homeomorphism
to its intersection with an open set. This file provides the same operation for Mathlib's
`PartialDiffeomorph`: the restriction is still `C^n` in both directions, because both of its
domains are subsets of the original ones. It is used to make charts small, for example to make
finitely many charts centred at distinct points pairwise disjoint. A partial diffeomorphism of `M`
also restricts to a partial diffeomorphism of any nonempty open subset of `M`, the analogue of
Mathlib's `OpenPartialHomeomorph.subtypeRestr`.

A partial diffeomorphism is also a diffeomorphism between its source and its target, each an open
subset carrying the charts Mathlib restricts to it. This is the analogue for partial
diffeomorphisms of Mathlib's `OpenPartialHomeomorph.toHomeomorphSourceTarget`, and lets results
about diffeomorphisms be applied to a partial diffeomorphism on its domain.

The file also records that the inclusion of an open subset in `M`, and of one open subset in a
larger one, with the charts Mathlib restricts to them, are local diffeomorphisms. Structures
defined through charts, such as orientations, can then be compared on an open subset and on the
ambient manifold. An open subset equal to the whole manifold is diffeomorphic to it through its
inclusion. A partial diffeomorphism from a nonempty open subset `U` of `M` to an open subset `V`
of `N` lifts to a partial diffeomorphism between the ambient manifolds. Its source and target are
the images of the original source and target under the inclusions. The source may be empty.
Composing a diffeomorphism between open subsets with a partial diffeomorphism gives a
diffeomorphism onto an open subset wherever the first map lands in the source of the second.

## Main declarations

* `OpenPartialHomeomorph.contMDiffOn_subtypeRestr`,
  `OpenPartialHomeomorph.contMDiffOn_subtypeRestr_symm`: restricting a partial homeomorphism that is
  `C^n` on its source, or whose inverse is `C^n` on its target, to an open subset keeps that
  property; `OpenPartialHomeomorph.mfderiv_subtypeRestr_symm_apply`: the inverse of the restriction
  has the differential of the original inverse.
* `PartialDiffeomorph.restrOpen`: the restriction of a partial diffeomorphism to an open set.
* `PartialDiffeomorph.subtypeRestr`: the restriction of a partial diffeomorphism to a nonempty open
  subset, as a partial diffeomorphism of that subset.
* `PartialDiffeomorph.toDiffeomorphSourceTarget`: a partial diffeomorphism as a diffeomorphism
  between its open source and its open target.
* `PartialDiffeomorph.subtypeVal`: the inclusion of a nonempty open subset as a partial
  diffeomorphism. Its underlying open partial homeomorphism is Mathlib's
  `TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe`.
* `PartialDiffeomorph.exists_ambient_of_opens`: a partial diffeomorphism out of a nonempty open
  subset lifts to a partial diffeomorphism out of the ambient manifold with the same target and
  the image of its source.
* `PartialDiffeomorph.liftOpens`: a partial diffeomorphism from a nonempty open subset to an open
  subset, viewed in the ambient manifolds. On the first open subset it has the
  values (`PartialDiffeomorph.liftOpens_comp_subtypeVal`) and the differentials
  (`PartialDiffeomorph.mfderiv_liftOpens_apply_coe`) of the original one. Inversion commutes with
  lifting (`PartialDiffeomorph.liftOpens_symm`), so the same formulas apply to the inverse.
  For equalities of bundled maps, `PartialDiffeomorph.liftOpens_def` gives the full composition
  with the two inclusions, including the values outside the open subsets.
* `PartialDiffeomorph.mfderiv_trans_liftOpens_eq`: precomposing a partial diffeomorphism with a
  lifted correction that fixes a point to first order preserves the differential there.
* `Diffeomorph.ofTop`: an open subset equal to `⊤` is diffeomorphic to the ambient manifold.
* `Diffeomorph.nestedOpen`: for nested open subsets `U ≤ D`, the preimage of `U` in `D` is
  diffeomorphic to `U`. It compares structures on a restriction to `D` followed by a restriction
  to `U` with the direct restriction to `U`.
* `TauCeti.isLocalDiffeomorph_subtype_val`, `TauCeti.isLocalDiffeomorph_inclusion`: the inclusions
  of an open subset in `M` and in a larger open subset are `C^n` local diffeomorphisms.
* `TauCeti.bijective_mfderiv_subtype_val`, `TauCeti.bijective_mfderiv_inclusion`: the inclusions
  of an open subset in `M` and in a larger open subset have bijective differentials.
* `Submodule.comap_mfderiv_subtype_val`: pulling a subspace of `T_x M` back along the differential
  of the inclusion of an open subset gives the same subspace.
* `IsLocalDiffeomorphAt.exists_partialDiffeomorph_eqOn`: a local diffeomorphism at `x` agrees with
  a partial diffeomorphism whose source contains `x` and lies in a prescribed neighbourhood of `x`.
* `PartialDiffeomorph.exists_diffeomorph_opens_comp_eq`: the composite of a diffeomorphism between
  open subsets with a partial diffeomorphism is a diffeomorphism onto an open subset when
  restricted to an open set mapped into the source of the partial diffeomorphism.
-/

public section

open Set
open scoped Manifold

namespace OpenPartialHomeomorph

variable {𝕜 E H M E' H' N : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] {n : WithTop ℕ∞} {e : OpenPartialHomeomorph M N}
  {U : TopologicalSpace.Opens M}

end OpenPartialHomeomorph

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

section RestrOpen

variable (Φ : PartialDiffeomorph I J M N n) {s : Set M}

/-- The restriction of a partial diffeomorphism to an open set `s`: its source is
`Φ.source ∩ s`, and its target is the image of that set. -/
def restrOpen (s : Set M) (hs : IsOpen s) : PartialDiffeomorph I J M N n where
  toPartialEquiv := (Φ.toOpenPartialHomeomorph.restrOpen s hs).toPartialEquiv
  open_source := (Φ.toOpenPartialHomeomorph.restrOpen s hs).open_source
  open_target := (Φ.toOpenPartialHomeomorph.restrOpen s hs).open_target
  contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
  contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left

/-- The underlying open partial homeomorphism of the restriction to `s` is Mathlib's restriction
to that open set. -/
@[simp]
theorem restrOpen_toOpenPartialHomeomorph (hs : IsOpen s) :
    (Φ.restrOpen s hs).toOpenPartialHomeomorph = Φ.toOpenPartialHomeomorph.restrOpen s hs :=
  (rfl)

/-- The source of the restriction to `s` is `Φ.source ∩ s`. -/
@[simp]
theorem restrOpen_source (hs : IsOpen s) : (Φ.restrOpen s hs).source = Φ.source ∩ s :=
  (rfl)

/-- The restriction has the same forward map. -/
@[simp]
theorem coe_restrOpen (hs : IsOpen s) : ⇑(Φ.restrOpen s hs) = Φ :=
  (rfl)

/-- The open partial homeomorphism of a partial diffeomorphism has its source. -/
theorem toOpenPartialHomeomorph_source :
    Φ.toOpenPartialHomeomorph.source = Φ.source :=
  congrArg PartialEquiv.source (Φ.toOpenPartialHomeomorph_toPartialHomeomorph_toPartialEquiv)

/-- The inverse of the open partial homeomorphism of a partial diffeomorphism is the inverse
function of the partial diffeomorphism. -/
@[simp]
theorem coe_toOpenPartialHomeomorph_symm :
    ⇑Φ.toOpenPartialHomeomorph.symm = Φ.symm :=
  (rfl)

end RestrOpen

section SubtypeRestr

variable (Φ : PartialDiffeomorph I J M N n)

end SubtypeRestr

section SubtypeVal

/-- The inclusion of a nonempty open subset `U` of `M`, charted by the restrictions of the charts
of `M`, as a `C^n` partial diffeomorphism from `U` to `M`. Its source is all of `U` and its target
is `U`. The nonemptiness hypothesis provides the junk values of the inverse off `U`. -/
noncomputable def subtypeVal (I : ModelWithCorners 𝕜 E H) (n : WithTop ℕ∞)
    (U : TopologicalSpace.Opens M) (hU : Nonempty U) : PartialDiffeomorph I I U M n where
  toPartialEquiv := (U.openPartialHomeomorphSubtypeCoe hU).toPartialEquiv
  open_source := (U.openPartialHomeomorphSubtypeCoe hU).open_source
  open_target := (U.openPartialHomeomorphSubtypeCoe hU).open_target
  contMDiffOn_toFun := contMDiff_subtypeVal.contMDiffOn
  contMDiffOn_invFun := (TauCeti.ContMDiffOn.subtypeVal_comp_iff U _ _).1 <|
    contMDiffOn_id.congr fun _ hz ↦ (U.openPartialHomeomorphSubtypeCoe hU).right_inv hz

end SubtypeVal

section LiftOpens

variable {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
  (Ψ : PartialDiffeomorph I J U V n) (hU : Nonempty U)

end LiftOpens

end PartialDiffeomorph

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An open subset `U` of `M` equal to `⊤` is `C^n` diffeomorphic to `M` through its inclusion. -/
def ofTop (U : TopologicalSpace.Opens M) (hU : U = ⊤) : U ≃ₘ^n⟮I, I⟯ M where
  toFun := Subtype.val
  invFun x := ⟨x, hU.symm ▸ trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_subtypeVal
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff U _).mp contMDiff_id

/-- The diffeomorphism `Diffeomorph.ofTop` is the inclusion. -/
@[simp]
theorem ofTop_apply {U : TopologicalSpace.Opens M} {hU : U = ⊤} (x : U) :
    ofTop (I := I) (n := n) U hU x = x :=
  (rfl)

/-- The diffeomorphism `Diffeomorph.ofTop` is the inclusion, as a function. -/
theorem coe_ofTop {U : TopologicalSpace.Opens M} {hU : U = ⊤} :
    ⇑(ofTop (I := I) (n := n) U hU) = Subtype.val :=
  (rfl)

/-- The inverse of `Diffeomorph.ofTop` sends a point to itself, viewed in `U`. -/
@[simp]
theorem coe_ofTop_symm_apply {U : TopologicalSpace.Opens M} {hU : U = ⊤} (x : M) :
    ((ofTop (I := I) (n := n) U hU).symm x : M) = x :=
  (rfl)

/-- For nested open subsets `U ≤ D`, the preimage of `U` in `D` is diffeomorphic to `U`. -/
def nestedOpen {U D : TopologicalSpace.Opens M} (h : U ≤ D) :
    (TopologicalSpace.Opens.comap (⟨Subtype.val, continuous_subtypeVal⟩ : C(D, M)) U)
      ≃ₘ^n⟮I, I⟯ U where
  toFun x := ⟨x.val.val, x.property⟩
  invFun u := ⟨⟨u.val, h u.property⟩, u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff U _).mp
    ((contMDiff_subtypeVal (I := I) (U := D)).comp contMDiff_subtypeVal)
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    ((TauCeti.ContMDiff.subtypeVal_comp_iff D _).mp contMDiff_subtypeVal)

end Diffeomorph

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The inclusion of an open subset `U` of `M`, charted by the restrictions of the charts of `M`,
is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_subtype_val {U : TopologicalSpace.Opens M} :
    IsLocalDiffeomorph I I n (Subtype.val : U → M) := fun x ↦
  (PartialDiffeomorph.subtypeVal I n U ⟨x⟩).isLocalDiffeomorphAt I I n (mem_univ x)

end TauCeti

namespace IsLocalDiffeomorphAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {f : M → N} {x : M}

end IsLocalDiffeomorphAt

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {K : ModelWithCorners 𝕜 E' H'}
  {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]

end PartialDiffeomorph
