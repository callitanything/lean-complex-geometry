/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/Ext/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.FiveLemma
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic

/-!
# Transport and exactness lemmas for `Ext` groups

This file collects general `Ext` API that Mathlib does not state in this form:

* the transport of `Extⁿ(X, Y)` along isomorphisms `X ≅ X'` and `Y ≅ Y'`, additively as
  `TauCeti.extAddEquivOfIso` and `R`-linearly as `TauCeti.extLinearEquivOfIso`;
* `CategoryTheory.Abelian.Ext.mk₀_sub`, `CategoryTheory.Abelian.Ext.mk₀_nsmul`,
  `CategoryTheory.Abelian.Ext.sub_comp`, `CategoryTheory.Abelian.Ext.nsmul_comp`,
  `CategoryTheory.Abelian.Ext.zsmul_comp`, and `CategoryTheory.Abelian.Ext.comp_zsmul`:
  `Ext.mk₀` and composition of `Ext` classes respect differences, `ℕ`-multiples, and `ℤ`-scalar
  multiplication, complementing Mathlib's `mk₀_add`, `mk₀_neg`, `add_comp` and `neg_comp`;
* `CategoryTheory.Abelian.Ext.comp_assoc_of_first_deg_zero`: associativity of composition when the
  first class has degree zero, complementing Mathlib's `comp_assoc_of_second_deg_zero` and
  `comp_assoc_of_third_deg_zero`, and `CategoryTheory.Abelian.Ext.precomp_mk₀_comp`: precomposition
  with the class of a composite is the composite of the precompositions;
* in degree zero, `CategoryTheory.Abelian.Ext.addEquiv₀` is left inverse to
  `CategoryTheory.Abelian.Ext.mk₀` (`CategoryTheory.Abelian.Ext.addEquiv₀_mk₀`), and composition
  with `CategoryTheory.Abelian.Ext.mk₀ f` corresponds under `CategoryTheory.Abelian.Ext.addEquiv₀`
  to composition with `f` (`TauCeti.ext_addEquiv₀_mk₀_comp` and `TauCeti.ext_addEquiv₀_comp_mk₀`);
* the vanishing of `Extⁿ(X, Y)` when either of the two objects is a zero object, and its transport
  along an isomorphism of the first argument (`TauCeti.ext_eq_zero_of_iso`);
* precomposition with a morphism that factors through a projective object kills `Extⁿ⁺¹`
  (`TauCeti.ext_mk₀_comp_eq_zero_of_projective`), so `r` annihilates `Extⁿ⁺¹(X, Z)` when
  `r • 𝟙 X` factors through a projective object (`TauCeti.ext_smul_eq_zero_of_projective`);
* short exact cokernel sequences, the cokernel sequence of the chosen embedding into an injective
  object, a dimension-shift criterion for vanishing of the next `Ext` group, and
  dimension-shifting induction on `Ext` (`CategoryTheory.Abelian.Ext.induction_of_enoughInjectives`
  and `CategoryTheory.Abelian.Ext.induction_of_enoughProjectives`);
* Mathlib's long exact `Ext` sequences of a short exact sequence `S`, repackaged as
  `CategoryTheory.ShortComplex.ShortExact.extContravariantLongExactSeq` (a `TauCeti.LongExactSeq`)
  and as `Function.Exact` statements about the composition maps: `TauCeti.exact_postcomp` and
  `TauCeti.exact_precomp` for `CategoryTheory.Abelian.Ext.postcomp` and
  `CategoryTheory.Abelian.Ext.precomp`, and `TauCeti.exact_postcompOfLinear` and
  `TauCeti.exact_precompOfLinear` for their `R`-linear forms; `TauCeti.exact_precomp₁` and
  `TauCeti.exact_precompOfLinear₁` (respectively `TauCeti.exact_precomp₃` and
  `TauCeti.exact_precompOfLinear₃`) are the same repackaging one step further along the
  contravariant sequence, where the outgoing (respectively incoming) map is precomposition with
  the extension class; the covariant connecting positions are
  `TauCeti.exact_postcomp₁` and `TauCeti.exact_postcomp₃`, with `R`-linear forms
  `TauCeti.exact_postcompOfLinear₁` and `TauCeti.exact_postcompOfLinear₃`;
* dimension shifting: the connecting map `Extⁿ⁺¹(P, S.X₃) ⟶ Extⁿ⁺²(P, S.X₁)` of a short exact
  sequence `S` is bijective when `Extⁿ⁺¹(P, S.X₂)` and `Extⁿ⁺²(P, S.X₂)` vanish
  (`CategoryTheory.ShortComplex.ShortExact.extClass_postcomp_bijective`);
* restriction along `S.f` is a bijection `Extⁿ⁺¹(S.X₂, Y) ⟶ Extⁿ⁺¹(S.X₁, Y)` when the cokernel
  `S.X₃` is projective
  (`CategoryTheory.ShortComplex.ShortExact.precomp_mk₀_f_bijective_of_projective`);
* the right-exact case of the five lemma for covariant `Ext` along a morphism of short exact
  sequences: when `Ext^{j + 1}(P, S₁.X₂)` and `Ext^{j + 1}(P, S₂.X₂)` vanish, surjectivity on the
  second and bijectivity on the third terms in degree `j` give bijectivity on the first terms in
  degree `j + 1` (`CategoryTheory.ShortComplex.ShortExact.postcomp_mk₀_τ₁_bijective`);
* precomposition with `S.g` is injective on `Extⁿ(-, Y)` when precomposition with `S.f` is onto
  `Extⁿ⁻¹(S.X₁, Y)` (`CategoryTheory.ShortComplex.ShortExact.precomp_mk₀_g_injective`);
* extension of morphisms along a short exact sequence `S` whose cokernel `S.X₃` has
  `Ext¹(S.X₃, Y) = 0` (`CategoryTheory.ShortComplex.ShortExact.exists_f_comp_eq_of_ext_eq_zero`),
  and conversely when `S.X₂` is projective
  (`CategoryTheory.ShortComplex.ShortExact.ext_eq_zero_of_exists_f_comp_eq`);
* the vanishing of morphisms from `X` placed in degree `n` to `Y` placed in degree zero in the
  derived category when `Extⁿ(X, Y) = 0` (`DerivedCategory.singleFunctor_hom_eq_zero_of_ext`).

The exactness statements are `CategoryTheory.Abelian.Ext.covariant_sequence_exact₂` and
`CategoryTheory.Abelian.Ext.contravariant_sequence_exact₂` with the vanishing of the composite
supplied, which is what makes them usable with the `Function.Exact` API.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Sections 2.4--2.7, for `Ext` and its long
  exact sequences.
* `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
  file `src/Lib/Cohomology/Etale/Basic.lean` (`H.dimension_shift_induction`), from which
  `CategoryTheory.Abelian.Ext.induction_of_enoughInjectives` and its projective dual are adapted.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w v u t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-! ### Transport along isomorphisms -/

variable {X X' Y Y' : C}

/-! ### Composition in degree zero -/

/-- In degree zero, postcomposing with `Ext.mk₀ f` is postcomposing with `f` in the category. -/
theorem ext_addEquiv₀_comp_mk₀ {Z : C} (x : Ext.{w} X Y 0) (f : Y ⟶ Z) :
    Ext.addEquiv₀ (x.comp (Ext.mk₀ f) (add_zero 0)) = Ext.addEquiv₀ x ≫ f := by
  apply (Ext.mk₀_bijective _ _).injective
  rw [Ext.mk₀_addEquiv₀_apply, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]

/-! ### Vanishing against a zero object -/

/-! ### Morphisms factoring through a projective object -/

/-! ### Dimension shifting along an injective embedding -/

section DimensionShift

variable [EnoughInjectives C]

/-- The cokernel sequence `Y ⟶ Injective.under Y ⟶ cokernel (Injective.ι Y)` of the chosen
embedding of an object into an injective object. It is written with `ShortComplex.mk`, so that
its three objects are reducibly `Y`, `Injective.under Y` and `cokernel (Injective.ι Y)`. -/
noncomputable abbrev injectiveCokernelSequence (Y : C) : ShortComplex C :=
  ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)

omit [HasExt C] in
/-- The cokernel sequence of the chosen embedding into an injective object is short exact. -/
lemma injectiveCokernelSequence_shortExact (Y : C) :
    (injectiveCokernelSequence Y).ShortExact :=
  cokernelSequence_shortExact _

end DimensionShift

/-! ### The long exact sequences as `Function.Exact` statements -/

variable {S : ShortComplex C}

end TauCeti

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

end CategoryTheory.Abelian.Ext

namespace CategoryTheory.ShortComplex.ShortExact

open CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {S : ShortComplex C}
  (hS : S.ShortExact)
include hS

/-- **Dimension shifting.** If `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` is short exact and
`Extⁿ⁺¹(P, S.X₂)` and `Extⁿ⁺²(P, S.X₂)` vanish, then the connecting map
`Extⁿ⁺¹(P, S.X₃) ⟶ Extⁿ⁺²(P, S.X₁)` is bijective. -/
theorem extClass_postcomp_bijective (P : C) {n m : ℕ} (h : n + 1 + 1 = m)
    (h₁ : Subsingleton (Ext.{w} P S.X₂ (n + 1))) (h₂ : Subsingleton (Ext.{w} P S.X₂ m)) :
    Function.Bijective (hS.extClass.postcomp P h) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₃ P hS x h hx
    rw [Subsingleton.elim z 0, Ext.zero_comp]
  · exact Ext.covariant_sequence_exact₁ P hS x (Subsingleton.elim _ _) h

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.ShortComplex.ShortExact

open CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

end CategoryTheory.ShortComplex.ShortExact

namespace DerivedCategory

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{t} C]

end DerivedCategory
