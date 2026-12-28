/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/MayerVietoris/Reduced.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.Category.ModuleCat.Biproducts

/-!
# The reduced Mayer–Vietoris connecting morphism

Let `U` and `V` be open subsets of a topological space `X` with `U ∪ V = X`. The Mayer–Vietoris
connecting morphism `Hₖ₊₁(X) ⟶ Hₖ(U ∩ V)` lands in the reduced homology of `U ∩ V`: in degree
zero, it is killed by the map to `H₀(U)`, which commutes with the augmentations. The resulting
morphism `TopCat.reducedMayerVietorisδ` is natural in maps of covered spaces. It is an epimorphism
as soon as the reduced homology of `U` and of `V` vanishes in degree `k`, and an isomorphism as soon
as it vanishes in degrees `k` and `k + 1`, in particular when `U` and `V` are contractible.

This is the form in which the Mayer–Vietoris sequence computes the homology of a sphere from its
cover by the complements of two antipodal points.

Coefficients are an object `R` of an abelian category with coproducts.

## Main definitions and results

* `TopCat.reducedMayerVietorisδ`: the connecting morphism `Hₖ₊₁(X) ⟶ H_redₖ(U ∩ V)`.
* `TopCat.reducedMayerVietorisδ_comp_ι`: it lifts the Mayer–Vietoris connecting morphism.
* `TopCat.reducedMayerVietorisδ_naturality`: naturality in maps of covered spaces.
* `TopCat.reducedMayerVietorisδ_coefficient_naturality`: naturality in the coefficients.
* `TopCat.epi_reducedMayerVietorisδ`: it is an epimorphism when `U` and `V` have vanishing
  reduced homology in its target degree.
* `TopCat.isIso_reducedMayerVietorisδ`: it is an isomorphism when `U` and `V` have vanishing
  reduced homology in the two adjacent degrees; `TopCat.isIso_reducedMayerVietorisδ_of_contractible`
  specializes this to contractible `U` and `V`.
* `TopCat.eq_zero_of_comp_reducedSingularHomologyFunctor_map_inclusion_of_union_eq_univ`: for an
  open cover `X = U ∪ V` with `H_redₖ₊₁(X) = 0`, a class of `U ∩ V` in degree `k` vanishing in `U`
  and in `V` is zero, by exactness of the Mayer–Vietoris sequence at `Hₖ(U ∩ V)`.
* `TopCat.eq_zero_of_comp_reducedSingularHomologyFunctor_map_inclusion`: the transport of the
  previous result to arbitrary open subsets `A` and `B` of a space with `H_redₖ₊₁(A ∪ B) = 0`.
* `TopCat.reducedMayerVietorisIsoOfIsZero`: for open subsets `A` and `B` of a space with vanishing
  reduced homology in degrees `k` and `k + 1`, the isomorphism `H_redₖ₊₁(A ∪ B) ≅ H_redₖ(A ∩ B)`.
* `TauCeti.bijective_singularHomologyMap_inclusion_prod_neg`: for an open cover `X = U ∪ V` with
  `Hₙ₊₁(X) = Hₙ₊₂(X) = 0`, the map `(i_U, -i_V)` on `Hₙ₊₁` is bijective.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.2, the reduced Mayer–Vietoris sequence.
* `TopPair.reducedSingularHomologyδ` for the connecting morphism in relative singular homology.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti

universe w v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {X : TopCat.{w}} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

/-- The Mayer–Vietoris connecting morphism `Hₖ₊₁(X) ⟶ Hₖ(U ∩ V)`, with its target written as the
singular homology of `U ∩ V`, the form in which reduced homology is defined. -/
private abbrev δ (k : ℕ) :
    (toSSet.obj X).homology R (k + 1) ⟶ ((singularHomologyFunctor C k).obj R).obj (of ↥(U ∩ V)) :=
  mayerVietorisδ R hU hV hUV (k + 1) k

/-- The Mayer–Vietoris connecting morphism followed by the map induced by `U ∩ V ⊆ U` vanishes,
since that map is the first component of the next map of the sequence. -/
private lemma δ_comp_homologyMap_inclusion (k : ℕ) :
    δ R hU hV hUV k ≫ ((singularHomologyFunctor C k).obj R).map
      (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := V)))) = 0 := by
  have := mayerVietorisδ_toBiprod R hU hV hUV (k + 1) k =≫ biprod.fst
  rwa [Category.assoc, SSet.mayerVietorisToBiprod_fst, zero_comp] at this

/-- The Mayer–Vietoris connecting morphism into degree zero followed by the augmentation of
`U ∩ V` vanishes, since the augmentation of `U ∩ V` factors through `H₀(U)`. -/
private lemma δ_comp_singularHomology₀ε :
    δ R hU hV hUV 0 ≫ (of ↥(U ∩ V)).singularHomology₀ε R = 0 := by
  rw [← singularHomologyMap_singularHomology₀ε R
    (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := V)))),
    reassoc_of% δ_comp_homologyMap_inclusion R hU hV hUV 0, zero_comp]

/-- The Mayer–Vietoris connecting morphism `Hₖ₊₁(X) ⟶ H_redₖ(U ∩ V)` of an open cover of `X` by `U`
and `V`, into the reduced singular homology of the intersection. It lifts the Mayer–Vietoris
connecting morphism through the inclusion of reduced into ordinary homology
(`TopCat.reducedMayerVietorisδ_comp_ι`). -/
def reducedMayerVietorisδ : (k : ℕ) →
    (toSSet.obj X).homology R (k + 1) ⟶ (reducedSingularHomologyFunctor R k).obj (of ↥(U ∩ V))
  | 0 => kernel.lift _ (δ R hU hV hUV 0) (δ_comp_singularHomology₀ε R hU hV hUV) ≫
      eqToHom (reducedSingularHomologyFunctor_zero_obj R _).symm
  | k + 1 => δ R hU hV hUV (k + 1) ≫ (reducedSingularHomologySuccIso R k).inv.app _

/-- The reduced Mayer–Vietoris connecting morphism followed by the inclusion of reduced into
ordinary homology is the Mayer–Vietoris connecting morphism. -/
@[reassoc (attr := simp)]
lemma reducedMayerVietorisδ_comp_ι (k : ℕ) :
    reducedMayerVietorisδ R hU hV hUV k ≫ (reducedSingularHomologyι R k).app (of ↥(U ∩ V)) =
      mayerVietorisδ R hU hV hUV (k + 1) k := by
  cases k with
  | zero => simp [reducedMayerVietorisδ]
  | succ k => simp [reducedMayerVietorisδ, ← reducedSingularHomologySuccIso_hom]

/-- **The reduced Mayer–Vietoris connecting morphism is an epimorphism when both open sets are
acyclic in its target degree**: if the reduced homology of `U` and of `V` vanishes in degree `k`,
then `Hₖ₊₁(X) ⟶ H_redₖ(U ∩ V)` is an epimorphism. -/
theorem epi_reducedMayerVietorisδ {k : ℕ}
    (hU₀ : IsZero ((reducedSingularHomologyFunctor R k).obj (of U)))
    (hV₀ : IsZero ((reducedSingularHomologyFunctor R k).obj (of V))) :
    Epi (reducedMayerVietorisδ R hU hV hUV k) := by
  -- Exactness at `Hₖ(U ∩ V)` identifies the image of the connecting morphism with the cycles of
  -- the map to `Hₖ(U) ⊞ Hₖ(V)`. The inclusion of reduced homology lands in these cycles, as the
  -- reduced homology of `U` and of `V` vanishes, and it is then an isomorphism onto them.
  let S := ShortComplex.mk _ _ (mayerVietorisδ_toBiprod R hU hV hUV (k + 1) k)
  -- The inclusion of reduced homology, with its target written as the homology of the singular
  -- simplicial set, the form in which the Mayer–Vietoris sequence is stated.
  let ι : (reducedSingularHomologyFunctor R k).obj (of ↥(U ∩ V)) ⟶ S.X₂ :=
    (reducedSingularHomologyι R k).app (of ↥(U ∩ V))
  have hι : ι ≫ S.g = 0 := by
    refine biprod.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, SSet.mayerVietorisToBiprod_fst, zero_comp]
      exact ((reducedSingularHomologyι R k).naturality _).symm.trans
        ((hU₀.eq_of_tgt _ 0 =≫ _).trans zero_comp)
    · rw [Category.assoc, SSet.mayerVietorisToBiprod_snd, Preadditive.comp_neg, zero_comp,
        neg_eq_zero]
      exact ((reducedSingularHomologyι R k).naturality _).symm.trans
        ((hV₀.eq_of_tgt _ 0 =≫ _).trans zero_comp)
  have : Mono ι := inferInstanceAs (Mono ((reducedSingularHomologyι R k).app _))
  have : Mono (S.liftCycles ι hι) := mono_of_mono_fac (S.liftCycles_i ι hι)
  have hδ : reducedMayerVietorisδ R hU hV hUV k ≫ S.liftCycles ι hι = S.toCycles := by
    rw [← cancel_mono S.iCycles, Category.assoc, S.liftCycles_i, S.toCycles_i]
    exact reducedMayerVietorisδ_comp_ι R hU hV hUV k
  have : Epi S.toCycles := (mayerVietoris_exact₁ R hU hV hUV (k + 1) k).epi_toCycles
  have : Epi (S.liftCycles ι hι) := epi_of_epi_fac hδ
  have : IsIso (S.liftCycles ι hι) := isIso_of_mono_of_epi _
  rw [← Category.comp_id (reducedMayerVietorisδ R hU hV hUV k),
    ← IsIso.hom_inv_id (S.liftCycles ι hι), ← Category.assoc, hδ]
  infer_instance

/-- **The reduced Mayer–Vietoris connecting morphism is an isomorphism when both open sets are
acyclic in the adjacent degrees**: if the reduced homology of `U` and of `V` vanishes in degrees
`k` and `k + 1`, then `Hₖ₊₁(X) ⟶ H_redₖ(U ∩ V)` is an isomorphism. -/
theorem isIso_reducedMayerVietorisδ {k : ℕ}
    (hU₁ : IsZero ((reducedSingularHomologyFunctor R (k + 1)).obj (of U)))
    (hV₁ : IsZero ((reducedSingularHomologyFunctor R (k + 1)).obj (of V)))
    (hU₀ : IsZero ((reducedSingularHomologyFunctor R k).obj (of U)))
    (hV₀ : IsZero ((reducedSingularHomologyFunctor R k).obj (of V))) :
    IsIso (reducedMayerVietorisδ R hU hV hUV k) := by
  -- Exactness at `Hₖ₊₁(X)` makes the Mayer–Vietoris connecting morphism a monomorphism, since
  -- `Hₖ₊₁(U) ⊞ Hₖ₊₁(V)` vanishes; the reduced connecting morphism is a factor of it.
  have hB : IsZero ((toSSet.obj (of U)).homology R (k + 1) ⊞
      (toSSet.obj (of V)).homology R (k + 1)) :=
    (biprod_isZero_iff _ _).2 ⟨hU₁.of_iso ((reducedSingularHomologySuccIso R k).app _).symm,
      hV₁.of_iso ((reducedSingularHomologySuccIso R k).app _).symm⟩
  have : Mono (δ R hU hV hUV k) :=
    (mayerVietoris_exact₃ R hU hV hUV (k + 1) k).mono_g (hB.eq_of_src _ _)
  have : Mono (reducedMayerVietorisδ R hU hV hUV k) :=
    mono_of_mono_fac (reducedMayerVietorisδ_comp_ι R hU hV hUV k)
  have := epi_reducedMayerVietorisδ R hU hV hUV hU₀ hV₀
  exact isIso_of_mono_of_epi _

/-- The reduced Mayer–Vietoris connecting morphism of an open cover by two contractible sets is an
isomorphism in every degree. -/
instance isIso_reducedMayerVietorisδ_of_contractible [ContractibleSpace U] [ContractibleSpace V]
    (k : ℕ) : IsIso (reducedMayerVietorisδ R hU hV hUV k) :=
  isIso_reducedMayerVietorisδ R hU hV hUV
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace R (of U) (k + 1))
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace R (of V) (k + 1))
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace R (of U) k)
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace R (of V) k)

variable {Y : TopCat.{w}} {U' V' : Set Y} (hU' : IsOpen U') (hV' : IsOpen V')
  (hUV' : U' ∪ V' = Set.univ) (f : X ⟶ Y) (hfU : Set.MapsTo f U U') (hfV : Set.MapsTo f V V')

/-- **Naturality of the reduced Mayer–Vietoris connecting morphism.** A map `f : X ⟶ Y` carrying
`U` into `U'` and `V` into `V'` commutes with the reduced connecting morphisms, where
`U ∩ V ⟶ U' ∩ V'` is the restriction of `f`. -/
@[reassoc]
lemma reducedMayerVietorisδ_naturality (k : ℕ) :
    reducedMayerVietorisδ R hU hV hUV k ≫
        (reducedSingularHomologyFunctor R k).map (ofHom ⟨(hfU.inter_inter hfV).restrict,
          f.hom.continuous.restrict (hfU.inter_inter hfV)⟩) =
      SSet.homologyMap (toSSet.map f) R (k + 1) ≫ reducedMayerVietorisδ R hU' hV' hUV' k := by
  rw [← cancel_mono ((reducedSingularHomologyι R k).app (of ↥(U' ∩ V'))), Category.assoc,
    (reducedSingularHomologyι R k).naturality, reducedMayerVietorisδ_comp_ι_assoc,
    Category.assoc, reducedMayerVietorisδ_comp_ι]
  exact mayerVietorisδ_naturality R hU hV hUV hU' hV' hUV' f hfU hfV (k + 1) k

end TopCat

namespace TauCeti

open Set Function
open ContinuousMap (singularHomologyMap)

end TauCeti

/-- **The reduced Mayer–Vietoris connecting morphism `Hₖ₊₁(X) ⟶ H~ₖ(U ∩ V)` of an open cover is
natural in the coefficients.** -/
@[reassoc]
lemma TopCat.reducedMayerVietorisδ_coefficient_naturality {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] [Abelian C] {R R' : C} (φ : R ⟶ R') {X : TopCat.{w}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (k : ℕ) :
    reducedMayerVietorisδ R hU hV hUV k ≫
        (TauCeti.reducedSingularHomologyCoefficientMap φ k).app (of ↥(U ∩ V)) =
      HomologicalComplex.homologyMap (((SSet.chainComplexFunctor C).map φ).app (toSSet.obj X))
          (k + 1) ≫
        reducedMayerVietorisδ R' hU hV hUV k := by
  rw [← cancel_mono ((TauCeti.reducedSingularHomologyι R' k).app (of ↥(U ∩ V)))]
  simp only [Category.assoc, TauCeti.reducedSingularHomologyCoefficientMap_app_comp_ι,
    reducedMayerVietorisδ_comp_ι_assoc, reducedMayerVietorisδ_comp_ι]
  exact mayerVietorisδ_coefficient_naturality φ hU hV hUV (k + 1) k rfl
