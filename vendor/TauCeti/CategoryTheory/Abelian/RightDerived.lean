/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/CategoryTheory/Abelian/RightDerived.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import TauCeti.Algebra.Homology.HomotopyCategory.Linear
public import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Basic

/-!
# Additivity, commutation with exact functors, and dimension shifting for right derived functors

Injective resolutions are additive after passing to the homotopy category: the sum of
two lifts is a lift of the sum, and lifts of the same morphism are homotopic. Thus right
derived functors of additive functors are additive. In the same way, over an `R`-linear
category a scalar multiple of a lift is a lift of the scalar multiple, so right derived functors
of `R`-linear functors are `R`-linear (`CategoryTheory.Functor.linear_rightDerived`). If the
functor is exact, its positive right derived functors vanish.

`CategoryTheory.NatIso.rightDerived` transports a natural isomorphism to right derived
functors, with the induced transformations as its hom and inverse.

Right derived functors also commute with exact functors which preserve injective objects
(`CategoryTheory.Functor.rightDerivedCompIso`): if `F ⋙ G ≅ H ⋙ F'` where `G` preserves
homology and `H` preserves homology and injective objects, then `RⁿF ⋙ G ≅ H ⋙ RⁿF'`.

The proof uses Mathlib's `InjectiveResolution.descHomotopy`, the uniqueness theorem for
lifts between injective resolutions.

## Dimension shifting

For a short exact sequence `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` with `I` injective, an injective resolution of `Q`
extends to one of `X` (`CategoryTheory.InjectiveResolution.ofShortExact`), which shifts the
right derived functors by one degree:

* `R^{n+2} G (X) ≅ R^{n+1} G (Q)` (`CategoryTheory.Functor.rightDerivedObjX₁IsoOfShortExact`), so
  `R^{n+1} G (Q)` vanishes if and only if `R^{n+2} G (X)` does
  (`CategoryTheory.Functor.isZero_rightDerived_obj_X₃_iff`);
* if `G` is left exact, then `R¹ G (X)` is the cokernel of `G I ⟶ G Q`
  (`CategoryTheory.Functor.rightDerivedOneIsoCokernel`), naturally in maps of such sequences
  (`CategoryTheory.Functor.rightDerivedOneIsoCokernel_inv_naturality`), so `G I ⟶ G Q` is an
  epimorphism if and only if `R¹ G (X)` vanishes
  (`CategoryTheory.Functor.epi_map_g_iff_isZero_rightDerived_one`), and
  `0 ⟶ G X ⟶ G I ⟶ G Q ⟶ 0` is short exact if and only if `R¹ G (X)` vanishes
  (`CategoryTheory.Functor.shortExact_map_iff_isZero_rightDerived_one`).

These are the dimension-shifting steps of inductive arguments on vanishing derived functors,
such as Leray's acyclicity theorem.

The composition comparison is computed on arbitrary chosen resolutions by
`Functor.rightDerivedCompIso_app_injectiveResolution`. Its special case with the identity as the
outer functor, `RⁿF ≅ H' ⋙ RⁿF''` for `F ≅ H' ⋙ F''`, is `Functor.rightDerivedPrecompIso`.
-/

public section

open CategoryTheory

universe v u

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]

/-- Choosing injective resolutions preserves scalar multiplication in the homotopy category. -/
instance linear_injectiveResolutions (R : Type*) [Semiring R] [Linear R C] :
    (injectiveResolutions C).Linear R where
  map_smul {X Y} f a := by
    let I := injectiveResolution X
    let J := injectiveResolution Y
    have h := InjectiveResolution.descHomotopy (a • f)
      (InjectiveResolution.desc (a • f) J I) (a • InjectiveResolution.desc f J I)
      (by simp) (by
        rw [Linear.comp_smul, InjectiveResolution.desc_commutes]
        -- morphisms out of `X[0]` are determined by their component in degree `0`
        refine HomologicalComplex.from_single_hom_ext ?_
        simp only [HomologicalComplex.comp_f, HomologicalComplex.smul_f_apply,
          HomologicalComplex.single_map_f_self, Linear.smul_comp, Linear.comp_smul,
          Category.assoc])
    exact (HomotopyCategory.eq_of_homotopy _ _ h).trans
      (Functor.map_smul (HomotopyCategory.quotient C (ComplexShape.up ℕ)) _ _)

variable {C} {D : Type*} [Category* D] [Abelian D]

/-- Right derived functors of a linear functor are linear. -/
instance Functor.linear_rightDerived (R : Type*) [Semiring R] [CategoryTheory.Linear R C]
    [CategoryTheory.Linear R D] (F : C ⥤ D) [F.Additive] [F.Linear R] (q : ℕ) :
    (F.rightDerived q).Linear R :=
  inferInstanceAs ((injectiveResolutions C ⋙ F.mapHomotopyCategory _ ⋙
    HomotopyCategory.homologyFunctor D _ q).Linear R)

/-! ### Dimension shifting

Let `0 ⟶ X ⟶ I ⟶ Q ⟶ 0` be a short exact sequence with `I` injective. An injective resolution
`Q ⟶ R⁰ ⟶ R¹ ⟶ ⋯` of `Q` extends to the injective resolution `X ⟶ I ⟶ R⁰ ⟶ R¹ ⟶ ⋯` of `X`
(`InjectiveResolution.ofShortExact`). Computing the right derived functors of `G` with these two
resolutions shifts degrees by one, without the long exact sequence of right derived functors. -/

section DimensionShift

open Limits

namespace Functor

variable (G : C ⥤ D) [G.Additive] {S : ShortComplex C} (hS : S.ShortExact) [Injective S.X₂]

end Functor

end DimensionShift

end CategoryTheory

/-! ### Chosen-resolution computation of the native composition comparison -/

universe u' v' u₂ v₂ u₃ v₃

namespace CategoryTheory.Functor
variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

section Component
variable {C' : Type u₂} [Category.{v₂} C'] [Abelian C'] [HasInjectiveResolutions C']
  {D' : Type u₃} [Category.{v₃} D'] [Abelian D']
  (F : C ⥤ D) [F.Additive]
  (G : D ⥤ D') [G.Additive] [G.PreservesHomology]
  (H' : C ⥤ C') [H'.Additive] [H'.PreservesInjectiveObjects] [H'.PreservesHomology]
  (F' : C' ⥤ D') [F'.Additive] (e : F ⋙ G ≅ H' ⋙ F')

end Component
end CategoryTheory.Functor
