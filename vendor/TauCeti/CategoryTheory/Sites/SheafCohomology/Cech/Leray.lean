/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Sites/SheafCohomology/Cech/Leray.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.DegreeZero
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Exact
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Injective
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# Leray's acyclicity theorem for a covering of a site

Let `(C, J)` be a site with finite products and a terminal object `T`, let `U` be a family of
objects covering the terminal object (`CategoryTheory.GrothendieckTopology.CoversTop`), and let
`F` be an abelian sheaf with no cohomology in positive degrees on any finite product
`U (a 0) × ⋯ × U (a m)` of members of `U` (a *Leray covering* for `F`). Then the Čech
cohomology `Hⁿ(U, F)`, the cohomology of the Čech complex `Č(U, F)`, is isomorphic to the sheaf
cohomology `Hⁿ(F)` in every degree, naturally in `F`
(`TauCeti.CategoryTheory.homologyCechComplexIsoH`).

For a covering `{Uᵢ ⟶ V}` of an object `V` of a site with fibre products, it can be applied to
the site `C/V`, whose products are the fibre products over `V`. For an open cover of a
topological space it is `TauCeti.Topology.homologyCechComplexIsoH`, which is derived from it.

The proof is by dimension shifting. Embed `F` into an injective sheaf `I`, with cokernel `Q`.

* On every finite product `V` of members of `U`, the sequence of sections
  `0 ⟶ F(V) ⟶ I(V) ⟶ Q(V) ⟶ 0` is exact, because `H¹(V, F) = 0`; so the Čech complexes form a
  short exact sequence `0 ⟶ Č(U, F) ⟶ Č(U, I) ⟶ Č(U, Q) ⟶ 0`.
* `Č(U, I)` has no cohomology in positive degrees, as for every injective abelian sheaf
  (`TauCeti.CategoryTheory.exactAt_cechComplexFunctor_obj_obj_of_injective`). This holds on
  any site, so the argument uses it in place of the flasqueness of injective sheaves on a
  topological space. Nor has `I` sheaf cohomology in positive degrees. The two long exact
  sequences then give `Hⁿ⁺¹(U, F) ≅ Hⁿ(U, Q)` and `Hⁿ⁺¹(F) ≅ Hⁿ(Q)` for `n ≥ 1`, while in degree
  one both `H¹(U, F)` and `H¹(F)` are the cokernel of `I(T) ⟶ Q(T)`, since `H⁰(U, -)` and
  `H⁰(-)` are both global sections.
* `Q` is again acyclic on the finite products, as `Hᵏ(V, Q) ≅ Hᵏ⁺¹(V, F)` for `k ≥ 1`.

Induction on the degree, for all sheaves at once, concludes.

## Main results

* `TauCeti.CategoryTheory.cechInjectiveCokernelSequence`: the sequence of Čech complexes of the
  chosen injective cokernel sequence `0 ⟶ F ⟶ I ⟶ Q ⟶ 0`, with its maps
  `TauCeti.CategoryTheory.cechInjectiveCokernelSequenceMap` induced by morphisms of sheaves and
  `TauCeti.CategoryTheory.cechInjectiveCokernelSequenceRefinement` induced by refinements of
  families; it is left exact (`TauCeti.CategoryTheory.cechInjectiveCokernelSequence_exact`), and
  short exact when `F` has no first cohomology on the finite products of members of `U`
  (`TauCeti.CategoryTheory.cechInjectiveCokernelSequence_shortExact`);
* `TauCeti.CategoryTheory.homologyCechComplexIsoH`: for a Leray covering `U`, `Hⁿ(U, F) ≅ Hⁿ(F)`
  for every `n`;
* `TauCeti.CategoryTheory.homologyMap_comp_homologyCechComplexIsoH_hom`: this isomorphism is
  natural in `F`;
* `TauCeti.CategoryTheory.homologyCechComplexIsoH_zero`: in degree `0` it is the identification of
  both groups with the global sections (`TauCeti.CategoryTheory.homologyZeroCechIso`);
* `TauCeti.CategoryTheory.δ_comp_homologyCechComplexIsoH_one_hom` and
  `TauCeti.CategoryTheory.δ_comp_homologyCechComplexIsoH_succ_hom`: it intertwines the connecting
  maps of the Čech and sheaf injective cokernel sequences;
* `TauCeti.CategoryTheory.homologyMap_cechComplexMap_comp_homologyCechComplexIsoH_hom`: it is
  compatible with refinement of Leray coverings.

## References

The formalization is adapted from split 6 of the
[lookahead development](https://github.com/roed-math/TauCeti-w2-fresh/tree/lookahead/SchemeAndStackFoundations/leray-spectral-sequence),
at commit `877ee62`
(<https://github.com/roed-math/TauCeti-w2-fresh/tree/877ee6253118ae038b46aca137f48841db354fe9>).
The degree `0` part of that development is in
`TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.DegreeZero`.

* [Stacks: Tag 03AV](https://stacks.math.columbia.edu/tag/03AV), Section 21.10 on Čech cohomology
  and cohomology, and [Stacks: Tag 03OW](https://stacks.math.columbia.edu/tag/03OW), for Leray's
  acyclicity theorem.
* R. Hartshorne, *Algebraic Geometry*, Exercise III.4.11, for an open cover of a topological space.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w' v u

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] {ι : Type v} (U : ι → C) {T : C} (hT : IsTerminal T)
  (hU : J.CoversTop U)

/-! ### The Čech complexes of an injective cokernel sequence -/

variable [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]

/-- The sequence of Čech complexes `0 ⟶ Č(U, F) ⟶ Č(U, I) ⟶ Č(U, Q) ⟶ 0` of the chosen injective
cokernel sequence `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` (`TauCeti.injectiveCokernelSequence`) for the family `U`.
It is short exact when `F` has no first cohomology on the finite products of members of `U`. -/
abbrev cechInjectiveCokernelSequence (F : Sheaf J AddCommGrpCat.{v}) :
    ShortComplex (CochainComplex AddCommGrpCat.{v} ℕ) :=
  -- this is `((injectiveCokernelSequence F).map (sheafToPresheaf _ _)).map (cechComplexFunctor U)`,
  -- restated so that its objects are syntactically the Čech complexes of `F`, `I` and `Q`
  ShortComplex.mk ((cechComplexFunctor U).map (Injective.ι F).hom)
    ((cechComplexFunctor U).map (cokernel.π (Injective.ι F)).hom)
    (((injectiveCokernelSequence F).map (sheafToPresheaf _ AddCommGrpCat.{v})).map
      (cechComplexFunctor U)).zero

/-- The sequence of Čech complexes of the chosen injective cokernel sequence is left exact: it is
exact at `Č(U, I)`. -/
theorem cechInjectiveCokernelSequence_exact (F : Sheaf J AddCommGrpCat.{v}) :
    (cechInjectiveCokernelSequence U F).Exact :=
  (injectiveCokernelSequence_shortExact F).exact.map_of_mono_of_preservesKernel
    (sheafToPresheaf _ AddCommGrpCat.{v} ⋙ cechComplexFunctor U) inferInstance inferInstance

/-- The sequence of Čech complexes of the chosen injective cokernel sequence is left exact: the
map `Č(U, F) ⟶ Č(U, I)` is a monomorphism. -/
instance mono_cechInjectiveCokernelSequence_f (F : Sheaf J AddCommGrpCat.{v}) :
    Mono (cechInjectiveCokernelSequence U F).f :=
  Functor.map_mono (sheafToPresheaf _ AddCommGrpCat.{v} ⋙ cechComplexFunctor U) (Injective.ι F)

/-- A morphism of families `U ⟶ V` induces a morphism from the sequence of Čech complexes of the
chosen injective cokernel sequence for `V` to that for `U`, through `cechComplexMap`. -/
def cechInjectiveCokernelSequenceRefinement {κ : Type v} (V : κ → C)
    (F : Sheaf J AddCommGrpCat.{v}) (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    cechInjectiveCokernelSequence V F ⟶ cechInjectiveCokernelSequence U F where
  τ₁ := cechComplexMap F.obj φ
  τ₂ := cechComplexMap (Injective.under F).obj φ
  τ₃ := cechComplexMap (cokernel (Injective.ι F)).obj φ
  comm₁₂ := (cechComplexMap_naturality F.obj (Injective.ι F).hom φ).symm
  comm₂₃ := (cechComplexMap_naturality (Injective.under F).obj
    (cokernel.π (Injective.ι F)).hom φ).symm

/-- On the first term, the refinement map of Čech sequences is the refinement map of `F`. -/
@[simp]
theorem cechInjectiveCokernelSequenceRefinement_τ₁ {κ : Type v} (V : κ → C)
    (F : Sheaf J AddCommGrpCat.{v}) (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    (cechInjectiveCokernelSequenceRefinement U V F φ).τ₁ = cechComplexMap F.obj φ :=
  (rfl)

/-- On the quotient term, the refinement map of Čech sequences is the refinement map of `Q`. -/
@[simp]
theorem cechInjectiveCokernelSequenceRefinement_τ₃ {κ : Type v} (V : κ → C)
    (F : Sheaf J AddCommGrpCat.{v}) (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    (cechInjectiveCokernelSequenceRefinement U V F φ).τ₃ =
      cechComplexMap (cokernel (Injective.ι F)).obj φ :=
  (rfl)

/-! ### Dimension shifting -/

variable [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]

variable {U}

variable (U)

include hU

/-! ### Leray's theorem -/

end TauCeti.CategoryTheory
