module

import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Regular
public import ComplexGeometry.Sheaf.HolomorphicForm.Basic
public import ANNS.ChapterIII.BundleOpenSections
public import ANNS.ChapterIII.HolomorphicOmega
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Model

/-!
# The two sheaves of holomorphic forms

The isomorphism is given at each point by the values of an element of the
exterior power on tangent vectors, with no factor and no sign.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold Topology
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open HolBundle HolBundle.Presentation
open ComplexGeometry TopologicalSpace IsManifold Filter CategoryTheory Opposite

namespace ComplexGeometry.ANNSComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (p : ℕ)

/-- Sections over any open set, including the empty one. -/
theorem forms_isSection_iff (U : Opens M) (s : ∀ y : U, (Tangent.forms (pure E M e) p).V y.val) :
    (Tangent.forms (pure E M e) p).data.IsSection U s ↔
      (fun y ↦ formModelEquiv E e p (s y)) ∈ HolomorphicForm.sections E p U := by
  let P := (Tangent.forms (pure E M e) p).data
  rw [P.section_iff]
  refine forall_congr' fun x ↦ forall_congr' fun hx ↦ ?_
  rw [good_forms_iff]
  have he : HolomorphicDeRham.representative (fun y ↦ formModelEquiv E e p (s y)) =ᶠ[𝓝 x]
      formValue E M e p (Presentation.extend s) :=
    HolomorphicDeRham.representative_eventuallyEq (fun y ↦ by
      change _ = formModelEquiv E e p (Presentation.extend s y.val)
      rw [Presentation.extend_eq]) hx
  exact ⟨fun h ↦ h.congr he.symm,fun h ↦ h.congr he⟩

/-- The values of a section of the exterior power bundle. -/
def formSectionMap (U : Opens M) :
    ((Tangent.forms (pure E M e) p).data.sheaf).val.obj (op U) →ₗ[
      (coordinateAtlas E M e).scalarSheaf.obj.obj (op U)]
        (changeBase E M e (HolomorphicForm.moduleSheaf E M p)).val.obj (op U) where
  toFun s := (⟨fun y ↦ formModelEquiv E e p ((Tangent.forms (pure E M e) p).data.predicate.ev s y),
    (forms_isSection_iff E M e p U _).mp ((Tangent.forms (pure E M e) p).data.ev_section s)⟩ :
      HolomorphicForm.sections E p U)
  map_add' s t := HolomorphicForm.sections_ext fun y ↦ map_add (formModelEquiv E e p)
    ((Tangent.forms (pure E M e) p).data.predicate.ev s y)
    ((Tangent.forms (pure E M e) p).data.predicate.ev t y)
  map_smul' a s := HolomorphicForm.sections_ext fun y ↦ map_smul (formModelEquiv E e p) (a.val y)
    ((Tangent.forms (pure E M e) p).data.predicate.ev s y)

theorem formSectionMap_apply (U : Opens M)
    (s : ((Tangent.forms (pure E M e) p).data.sheaf).val.obj (op U)) (y : U) :
    (show HolomorphicForm.sections E p U from formSectionMap E M e p U s).val y =
      formModelEquiv E e p ((Tangent.forms (pure E M e) p).data.predicate.ev s y) := rfl

theorem formSectionMap_bijective (U : Opens M) : Function.Bijective (formSectionMap E M e p U) := by
  let P := (Tangent.forms (pure E M e) p).data
  constructor
  · intro s t h
    apply P.predicate.ext
    intro y
    apply (formModelEquiv E e p).injective
    exact congrArg (fun f : HolomorphicForm.sections E p U ↦ f.val y) h
  · intro s
    let f : ∀ y : U, (Tangent.forms (pure E M e) p).V y.val :=
      fun y ↦ (formModelEquiv E e p).symm ((show HolomorphicForm.sections E p U from s).val y)
    have hs : (fun y ↦ formModelEquiv E e p (f y)) =
        (show HolomorphicForm.sections E p U from s).val :=
      funext fun y ↦ (formModelEquiv E e p).apply_symm_apply _
    have hf : P.IsSection U f := (forms_isSection_iff E M e p U f).mpr
      (hs ▸ (show HolomorphicForm.sections E p U from s).property)
    refine ⟨P.ofSection hf,HolomorphicForm.sections_ext fun y ↦ ?_⟩
    change formModelEquiv E e p (P.predicate.ev (P.ofSection hf) y) = _
    rw [P.ev_ofSection]
    exact congrFun hs y

/-- The sheaf of holomorphic forms agrees with the sections of the exterior
power of the holomorphic cotangent bundle, for every degree. -/
def omegaIso : Tangent.omega (pure E M e) p ≅
    changeBase E M e (HolomorphicForm.moduleSheaf E M p) :=
  (SheafOfModules.forget _).preimageIso (PresheafOfModules.isoMk
    (fun U ↦ (LinearEquiv.ofBijective (formSectionMap E M e p U.unop)
      (formSectionMap_bijective E M e p U.unop)).toModuleIso)
    (by intro A B f; ext; rfl))

theorem omegaIso_hom_app (U : Opens M)
    (s : ((Tangent.forms (pure E M e) p).data.sheaf).val.obj (op U)) :
    (omegaIso E M e p).hom.val.app (op U) s = formSectionMap E M e p U s := by
  change (((SheafOfModules.forget _).map (omegaIso E M e p).hom).app (op U)) s = _
  simp only [omegaIso,Functor.preimageIso_hom,Functor.map_preimage]
  rfl

/-- The inverse has the given form as its values on tangent vectors. -/
theorem omegaIso_inv_app (U : Opens M) (s : HolomorphicForm.sections E p U) (y : U) :
    formModelEquiv E e p ((Tangent.forms (pure E M e) p).data.predicate.ev
      ((omegaIso E M e p).inv.val.app (op U) s) y) = s.val y := by
  let W := changeBase E M e (HolomorphicForm.moduleSheaf E M p)
  let t : W.val.obj (op U) := s
  have h : (omegaIso E M e p).hom.val.app (op U) ((omegaIso E M e p).inv.val.app (op U) t) = t :=
    congrArg (fun f : W ⟶ W ↦ (f.val.app (op U)).hom t) (omegaIso E M e p).inv_hom_id
  have hh := (omegaIso_hom_app E M e p U ((omegaIso E M e p).inv.val.app (op U) t)).symm.trans h
  exact congrArg (fun t : HolomorphicForm.sections E p U ↦ t.val y) hh

end ComplexGeometry.ANNSComparison
