/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Complex/StructureSheaf/LineBundle/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Opens
import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas
import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Topology.ContinuousOn.PuncturedNhds
import TauCeti.Topology.FiberBundle.Separation

/-!
# The sheaf of holomorphic sections of a holomorphic vector bundle

Let `V` be a complex vector bundle with model fibre `F` over a complex manifold `X` with model
`I`. Its sheaf of holomorphic sections assigns to an open set `U` the complex vector space of
sections `s : (x : U) → V x` whose bundled map `x ↦ ⟨x, s x⟩` into the total space is complex
analytic. When the coordinate changes of `V` are holomorphic (Mathlib's
`ContMDiffVectorBundle ω F V I`), this is the sheaf of sections of the holomorphic bundle `V`; for
`F = ℂ` it is the sheaf of sections of a holomorphic line bundle `L`, the sheaf `𝒪(L)` of
Forster's *Lectures on Riemann Surfaces*, §29. The construction itself needs only a vector bundle
structure on `V`: sums and scalar multiples of analytic sections are analytic by Mathlib's
`ContMDiffAt.add_section` and `ContMDiffAt.const_smul_section`.

The underlying sheaf of types is Mathlib's `TopCat.subsheafToTypes` for the local predicate
`TauCeti.holomorphicSectionLocalPredicate`. Analyticity of the bundled map is local, using
`TauCeti.contMDiffLocalPredicate` with independent source and target universes. The sheaf of complex
vector spaces has exactly this underlying presheaf of types, which gives its sheaf condition, as for
`TauCeti.holomorphicStructureSheafModules`.

## Main definitions

* `Bundle.Trivialization.holomorphicSectionLinearEquiv`: a holomorphic rank-one frame and
  model coordinate identify native bundle sections with native holomorphic functions inside
  its base set; this commutes with restriction and makes no integrability assertion.

* `TauCeti.holomorphicSectionSheaf.contMDiff_mk_iff_extendSection`: analyticity of a section over
  an open set, read through its extension by zero `TauCeti.extendSectionByZero`.
* `TauCeti.holomorphicBundleSections`: the holomorphic sections of `V` over an open set, as a
  complex subspace of all sections.
* `TauCeti.holomorphicBundleSections.topEquivContMDiffSection`: global holomorphic sections
  identified with native analytic sections, preserving their values in the original fibres.
* `TauCeti.holomorphicSectionSheaf`: the sheaf of holomorphic sections, as a
  `TopCat.Sheaf (ModuleCat.{max u v} ℂ)`.
* `TauCeti.holomorphicSectionSheaf.sectionEval`: evaluation of the sections over an open set at
  one of its points, a linear map to the fibre.
* `TauCeti.holomorphicSectionSheaf.homOfLinearMap`: the sheaf morphism induced by a fibrewise
  linear map whose total-space map is analytic.
* `TauCeti.holomorphicSectionSheaf.isoOfLinearEquiv`: the sheaf isomorphism induced by an
  isomorphism of holomorphic vector bundles.
* `TauCeti.holomorphicSectionSheaf.trivialIso`: the sheaf of the trivial line bundle is the
  holomorphic structure sheaf `TauCeti.holomorphicStructureSheafModules`.
* `TauCeti.holomorphicSectionSheaf.prodFst`, `prodSnd`, `prodInl`, `prodInr` and
  `TauCeti.holomorphicSectionSheaf.prodBicone`: the projections and inclusions of a direct sum
  `V₁ ×ᵇ V₂` on sheaves of sections.

## Main results

* `TauCeti.holomorphicSectionSheaf.existsUnique_gluing`: holomorphic sections that agree on
  overlaps glue uniquely; restriction is `TauCeti.holomorphicSectionSheaf.map_apply`.
  `TauCeti.holomorphicSectionSheaf.exists_gluing_of_le` restricts the glued section to any open
  set covered by the family.
* `TauCeti.holomorphicSectionSheaf.ext_nhdsNE`, `TauCeti.holomorphicSectionSheaf.eq_of_forall_ne`:
  over a base without isolated points, sections over an open set that agree on a punctured
  neighbourhood of every point, or off one point, are equal.
* `Bundle.Trivialization.sectionEval_surjective`: in a holomorphic frame, sections over an open
  set in the frame domain take every value in each fibre.
* `TauCeti.holomorphicSectionSheaf.sum_hom_app_apply` and
  `TauCeti.holomorphicSectionSheaf.comp_hom_app_apply`: finite sums and composites of morphisms of
  sheaves of holomorphic sections act pointwise on values.
* `TauCeti.holomorphicSectionSheaf.sectionEval_surjective_iff_of_linearEquiv`: isomorphic
  holomorphic vector bundles have sections taking every value at the same points; a bundle whose
  global sections take every value at every point is globally generated.
* `TauCeti.holomorphicSectionSheaf.prodBiconeIsBilimit`: the sheaf of sections of a direct sum
  `V₁ ×ᵇ V₂` is the biproduct of the two sheaves of sections.
* `TauCeti.holomorphicSectionSheaf.prodIso`: the resulting isomorphism with `⊞`. Finite direct
  sums are iterated binary ones.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §29.
-/

public noncomputable section

open Bundle CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContDiff Manifold Topology

universe u v

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (V : X → Type v) [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

/-- Analyticity of the bundled map `x ↦ ⟨x, s x⟩` into the total space, as a local predicate on
sections of `V` over open sets. -/
def holomorphicSectionLocalPredicate : TopCat.LocalPredicate (fun x : TopCat.of X ↦ V x) where
  pred {U} s := ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : U ↦ TotalSpace.mk' F (x : X) (s x))
  res {U W} i f h := by
    have hf := (contMDiffLocalPredicate_pred (I := I) (J := I.prod 𝓘(ℂ, F)) (n := ω)
      (fun x : W ↦ TotalSpace.mk' F (x : X) (f x))).mpr h
    exact (contMDiffLocalPredicate_pred (I := I) (J := I.prod 𝓘(ℂ, F)) (n := ω) _).mp
      ((contMDiffLocalPredicate I (I.prod 𝓘(ℂ, F)) ω X (TotalSpace F V)).res i _ hf)
  locality {U} f w := by
    apply (contMDiffLocalPredicate_pred (I := I) (J := I.prod 𝓘(ℂ, F)) (n := ω) _).mp
    apply (contMDiffLocalPredicate I (I.prod 𝓘(ℂ, F)) ω X (TotalSpace F V)).locality
    intro x
    obtain ⟨W, hx, i, hW⟩ := w x
    exact ⟨W, hx, i,
      (contMDiffLocalPredicate_pred (I := I) (J := I.prod 𝓘(ℂ, F)) (n := ω) _).mpr hW⟩

variable [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]

namespace holomorphicSectionSheaf

variable {I F V}

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V] in
/-- A section over an open set is analytic exactly when its extension by zero is analytic at
every point of the open set. -/
theorem contMDiff_mk_iff_extendSection {U : Opens X} (s : (x : U) → V x) :
    ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : U ↦ TotalSpace.mk' F (x : X) (s x)) ↔
      ∀ x : U, ContMDiffAt I (I.prod 𝓘(ℂ, F)) ω
        (fun y : X ↦ TotalSpace.mk' F y (extendSectionByZero s y)) x :=
  forall_congr' (contMDiffAt_mk_subtype_iff_extendSectionByZero s)

end holomorphicSectionSheaf

open holomorphicSectionSheaf in
/-- The holomorphic sections of `V` over an open set `U`, as a complex subspace of all sections:
those whose bundled map into the total space is complex analytic. -/
def holomorphicBundleSections (U : Opens X) : Submodule ℂ ((x : U) → V x) where
  carrier := {s | ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : U ↦ TotalSpace.mk' F (x : X) (s x))}
  zero_mem' := (contMDiff_zeroSection ℂ V).comp contMDiff_subtypeVal
  add_mem' {s t} hs ht := by
    refine (contMDiff_mk_iff_extendSection _).2 fun x ↦ ?_
    refine (((contMDiff_mk_iff_extendSection s).1 hs x).add_section
      ((contMDiff_mk_iff_extendSection t).1 ht x)).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds x.property] with y (hy : y ∈ U)
    simp [extendSectionByZero_of_mem _ hy]
  smul_mem' c s hs := by
    refine (contMDiff_mk_iff_extendSection _).2 fun x ↦ ?_
    refine (((contMDiff_mk_iff_extendSection s).1 hs x).const_smul_section
      (a := c)).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds x.property] with y (hy : y ∈ U)
    simp [extendSectionByZero_of_mem _ hy]

namespace holomorphicBundleSections

end holomorphicBundleSections

/-- The sheaf of holomorphic sections of a vector bundle `V` over a complex manifold, as a sheaf
of complex vector spaces. Its sections over `U` are the sections of `V` over `U` whose bundled
map into the total space is complex analytic. -/
def holomorphicSectionSheaf : TopCat.Sheaf (ModuleCat.{max u v} ℂ) (TopCat.of X) where
  obj :=
    { obj := fun U ↦ ModuleCat.of ℂ (holomorphicBundleSections I F V (unop U))
      map := fun h ↦ ModuleCat.ofHom
        { toFun := (TopCat.subsheafToTypes (holomorphicSectionLocalPredicate I F V)).obj.map h
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  property := by
    have : HasLimitsOfSize.{u, u} (ModuleCat.{max u v} ℂ) :=
      ModuleCat.hasLimitsOfSize.{u, u, max u v, 0}
    apply (Presheaf.isSheaf_iff_isSheaf_comp
      (Opens.grothendieckTopology (TopCat.of X)) _ (forget (ModuleCat.{max u v} ℂ))).2
    exact (TopCat.subsheafToTypes (holomorphicSectionLocalPredicate I F V)).property

namespace holomorphicSectionSheaf

/-- The section of `V` underlying a section of the sheaf. -/
def toFun {U : (Opens (TopCat.of X))ᵒᵖ} (s : (holomorphicSectionSheaf I F V).obj.obj U) :
    (x : ↥(unop U)) → V x :=
  Subtype.val (p := (· ∈ holomorphicBundleSections I F V (unop U))) s

instance (U : (Opens (TopCat.of X))ᵒᵖ) :
    CoeFun ((holomorphicSectionSheaf I F V).obj.obj U) (fun _ ↦ (x : ↥(unop U)) → V x) where
  coe := toFun I F V

variable {I F V}

/-- Sections of the sheaf are equal if they agree at every point. -/
@[ext]
theorem ext {U : (Opens (TopCat.of X))ᵒᵖ} {s t : (holomorphicSectionSheaf I F V).obj.obj U}
    (h : ∀ x, s x = t x) : s = t :=
  Subtype.ext (funext h)

/-- The bundled map of a section of the sheaf into the total space is complex analytic. -/
theorem contMDiff {U : (Opens (TopCat.of X))ᵒᵖ} (s : (holomorphicSectionSheaf I F V).obj.obj U) :
    ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : ↥(unop U) ↦ TotalSpace.mk' F (x : X) (s x)) :=
  s.property

/-- A section of `V` over `U` whose bundled map is complex analytic, as a section of the sheaf. -/
def ofContMDiff {U : Opens X} (s : (x : U) → V x)
    (hs : ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : U ↦ TotalSpace.mk' F (x : X) (s x))) :
    (holomorphicSectionSheaf I F V).obj.obj (op U) :=
  ⟨s, hs⟩

@[simp]
theorem ofContMDiff_apply {U : Opens X} (s : (x : U) → V x)
    (hs : ContMDiff I (I.prod 𝓘(ℂ, F)) ω (fun x : U ↦ TotalSpace.mk' F (x : X) (s x))) (x : U) :
    ofContMDiff s hs x = s x := (rfl)

@[simp]
theorem zero_apply {U : (Opens (TopCat.of X))ᵒᵖ} (x : ↥(unop U)) :
    (0 : (holomorphicSectionSheaf I F V).obj.obj U) x = 0 := (rfl)

@[simp]
theorem add_apply {U : (Opens (TopCat.of X))ᵒᵖ} (s t : (holomorphicSectionSheaf I F V).obj.obj U)
    (x : ↥(unop U)) : (s + t) x = s x + t x := (rfl)

@[simp]
theorem sub_apply {U : (Opens (TopCat.of X))ᵒᵖ} (s t : (holomorphicSectionSheaf I F V).obj.obj U)
    (x : ↥(unop U)) : (s - t) x = s x - t x := (rfl)

@[simp]
theorem smul_apply {U : (Opens (TopCat.of X))ᵒᵖ} (c : ℂ)
    (s : (holomorphicSectionSheaf I F V).obj.obj U) (x : ↥(unop U)) : (c • s) x = c • s x := (rfl)

/-- Restriction of sections of the sheaf restricts the underlying sections of `V`. -/
@[simp]
theorem map_apply {U W : (Opens (TopCat.of X))ᵒᵖ} (h : U ⟶ W)
    (s : (holomorphicSectionSheaf I F V).obj.obj U) (x : ↥(unop W)) :
    (holomorphicSectionSheaf I F V).obj.map h s x = s (Opens.inclusion (leOfHom h.unop) x) :=
  (rfl)

section LocalCoordinates

variable [ContMDiffVectorBundle ω F V I]
  (τ : Trivialization F (π F V)) [τ.IsLinear ℂ] (q : F ≃L[ℂ] ℂ)
  (hτa : τ.toOpenPartialHomeomorph ∈
    (contMDiffFiberwiseLinear X F I ω).maximalAtlas (TotalSpace F V))
  {U U' : Opens X}

/-- A holomorphic trivialization and a scalar model coordinate identify native holomorphic
bundle sections with native holomorphic functions on an open inside the frame's base set.
This is an equivalence of holomorphic sections, with no integrability assertion. -/
def _root_.Bundle.Trivialization.holomorphicSectionLinearEquiv
    (hτ : (U : Set X) ⊆ τ.baseSet) :
    (holomorphicSectionSheaf I F V).obj.obj (op U) ≃ₗ[ℂ]
      (holomorphicStructureSheafModules I X).obj.obj (op U) where
  toFun s := holomorphicStructureSheafModules.ofContMDiff
    (fun x : U ↦ q (τ.continuousLinearMapAt ℂ x (s x))) (by
      have hc := fun x : U ↦ ((τ.contMDiffAt_iff_of_mem_maximalAtlas hτa
        (f := fun x : U ↦ TotalSpace.mk' F (x : X) (s x))
        ((τ.mem_source).2 (hτ x.property))).1 ((contMDiff s) x)).2
      refine (q.contDiff.contMDiff.comp hc).congr fun x ↦ ?_
      simp only [Function.comp_apply]
      rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ τ (hτ x.property)])
  invFun f := ofContMDiff (fun x : U ↦ τ.symmL ℂ x (q.symm (f x))) (by
    intro x
    refine (τ.contMDiffAt_iff_of_mem_maximalAtlas hτa
      ((τ.mem_source).2 (hτ x.property))).2 ⟨contMDiff_subtypeVal x, ?_⟩
    refine ((q.symm.contDiff.contMDiff).contMDiffAt.comp x
      ((holomorphicStructureSheafModules.contMDiff f) x)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y ↦ by
      simp only [Function.comp_apply]
      rw [τ.symmL_apply (hτ y.property), τ.apply_mk_symm (hτ y.property)])
  left_inv s := by
    apply Subtype.ext
    funext x
    simp only [toFun, ofContMDiff, holomorphicStructureSheafModules.ofContMDiff_apply,
      q.symm_apply_apply, τ.symmL_continuousLinearMapAt (hτ x.property)]
  right_inv f := by
    apply holomorphicStructureSheafModules.ext
    intro x
    simp only [toFun, ofContMDiff, holomorphicStructureSheafModules.ofContMDiff_apply,
      τ.continuousLinearMapAt_symmL (hτ x.property), q.apply_symm_apply]
  map_add' s t := by
    apply holomorphicStructureSheafModules.ext
    intro x
    simp only [holomorphicStructureSheafModules.ofContMDiff_apply,
      holomorphicStructureSheafModules.add_apply, add_apply, map_add]
  map_smul' c s := by
    apply holomorphicStructureSheafModules.ext
    intro x
    simp only [holomorphicStructureSheafModules.ofContMDiff_apply,
      holomorphicStructureSheafModules.smul_apply, smul_apply, map_smul, RingHom.id_apply]

/-- Evaluation of a holomorphic section in a scalar frame coordinate. -/
@[simp]
theorem _root_.Bundle.Trivialization.holomorphicSectionLinearEquiv_apply
    (hτ : (U : Set X) ⊆ τ.baseSet)
    (s : (holomorphicSectionSheaf I F V).obj.obj (op U)) (x : U) :
    τ.holomorphicSectionLinearEquiv q hτa hτ s x = q (τ.continuousLinearMapAt ℂ x (s x)) := by
  exact holomorphicStructureSheafModules.ofContMDiff_apply _ _ x

/-- Evaluation of a holomorphic function as a section in its actual frame. -/
@[simp]
theorem _root_.Bundle.Trivialization.holomorphicSectionLinearEquiv_symm_apply
    (hτ : (U : Set X) ⊆ τ.baseSet)
    (f : (holomorphicStructureSheafModules I X).obj.obj (op U)) (x : U) :
    toFun I F V ((τ.holomorphicSectionLinearEquiv q hτa hτ).symm f) x =
      τ.symmL ℂ x (q.symm (f x)) := by rfl

/-- The local scalar coordinate of a native section commutes with native restriction. -/
theorem _root_.Bundle.Trivialization.holomorphicSectionLinearEquiv_restrict
    (hτ : (U : Set X) ⊆ τ.baseSet) (h : U' ≤ U)
    (s : (holomorphicSectionSheaf I F V).obj.obj (op U)) :
    τ.holomorphicSectionLinearEquiv q hτa ((SetLike.coe_subset_coe.2 h).trans hτ)
        ((holomorphicSectionSheaf I F V).obj.map (homOfLE h).op s) =
      (holomorphicStructureSheafModules I X).obj.map (homOfLE h).op
        (τ.holomorphicSectionLinearEquiv q hτa hτ s) := by
  apply holomorphicStructureSheafModules.ext
  intro x
  rw [holomorphicStructureSheafModules.map_apply,
    Trivialization.holomorphicSectionLinearEquiv_apply,
    Trivialization.holomorphicSectionLinearEquiv_apply, map_apply]

end LocalCoordinates

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  {V₁ : X → Type v} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℂ (V₁ x)] [VectorBundle ℂ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  {V₂ : X → Type v} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle F₂ V₂] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℂ (V₂ x)] [VectorBundle ℂ F₂ V₂]

/-! ### The trivial line bundle -/

section Trivial

/-- The holomorphic sections of the trivial line bundle over `U` are the holomorphic functions on
`U`. -/
private def trivialSectionsEquiv (U : Opens X) :
    (holomorphicSectionSheaf I ℂ (Trivial X ℂ)).obj.obj (op U) ≃ₗ[ℂ]
      (holomorphicStructureSheafModules I X).obj.obj (op U) where
  toFun s := holomorphicStructureSheafModules.ofContMDiff (fun x ↦ s x)
    (Trivial.contMDiff_mk_iff.1 (contMDiff s)).2
  invFun f := ofContMDiff (fun x ↦ f x)
    (Trivial.contMDiff_mk_iff.2
      ⟨contMDiff_subtypeVal, holomorphicStructureSheafModules.contMDiff f⟩)
  map_add' _ _ := holomorphicStructureSheafModules.ext fun _ ↦ by simp
  map_smul' _ _ := holomorphicStructureSheafModules.ext fun _ ↦ by simp
  left_inv _ := ext fun _ ↦ by simp
  right_inv _ := holomorphicStructureSheafModules.ext fun _ ↦ by simp

variable (I X) in
/-- The sheaf of holomorphic sections of the trivial line bundle `X × ℂ` is the holomorphic
structure sheaf, as a sheaf of complex vector spaces. -/
def trivialIso :
    holomorphicSectionSheaf I ℂ (Trivial X ℂ) ≅ holomorphicStructureSheafModules I X :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso <| NatIso.ofComponents
    (fun U ↦ (trivialSectionsEquiv U.unop).toModuleIso) fun {U W} h ↦ by
      induction U using Opposite.rec
      induction W using Opposite.rec
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      refine holomorphicStructureSheafModules.ext fun x ↦ ?_
      -- Erase the sheaf-to-presheaf and `ModuleCat` compositions, so that the evaluation lemmas
      -- of both sheaves apply.
      change trivialSectionsEquiv _ ((holomorphicSectionSheaf I ℂ (Trivial X ℂ)).obj.map h s) x =
        (holomorphicStructureSheafModules I X).obj.map h (trivialSectionsEquiv _ s) x
      simp [trivialSectionsEquiv]

end Trivial

/-! ### Direct sums -/

section Prod

variable (I F₁ V₁ F₂ V₂)

variable {I F₁ V₁ F₂ V₂}

end Prod

end holomorphicSectionSheaf

end TauCeti
