module

public import ComplexGeometry.Sheaf.HolomorphicDeRham.Cotangent
public import ComplexGeometry.Sheaf.HolomorphicForm.Basic

/-!
# Holomorphic forms of degree one and the cotangent sheaf

A covector and the alternating form in one variable with the same values
define the same section. No sign or factor is introduced.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicForm

open HolomorphicDeRham (representative representative_eventuallyEq)

open CategoryTheory Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Covectors on the model space as alternating forms in one variable. -/
@[expose] def covectorEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (E →L[ℂ] ℂ) ≃L[ℂ] (E [⋀^Fin 1]→L[ℂ] ℂ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℂ) (E := E) (F := ℂ)
    (0 : Fin 1)).toContinuousLinearEquiv

/-- A covector becomes the one-form with the same value on its single argument. -/
theorem covectorEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : E →L[ℂ] ℂ) (v : Fin 1 → E) : covectorEquiv E α v = α (v 0) := rfl

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U : Opens X} {x a : X}

theorem inFrame_covectorEquiv (α : X → E →L[ℂ] ℂ) :
    inFrame (fun y ↦ covectorEquiv E (α y)) a x = covectorEquiv E (chartCovector α a x) := by
  ext v
  rfl

private theorem regularAt_covectorEquiv (α : X → E →L[ℂ] ℂ) :
    RegularAt (fun y ↦ covectorEquiv E (α y)) x ↔ HolomorphicDeRham.RegularAt α x := by
  have h : inFrame (fun y ↦ covectorEquiv E (α y)) x = covectorEquiv E ∘ chartCovector α x :=
    funext fun _ ↦ inFrame_covectorEquiv α
  unfold RegularAt HolomorphicDeRham.RegularAt
  rw [h]
  exact contMDiffAt_equiv_comp_iff (covectorEquiv E)

theorem mem_sections_covectorEquiv (s : U → E →L[ℂ] ℂ) :
    (fun y ↦ covectorEquiv E (s y)) ∈ sections E 1 U ↔ s ∈ HolomorphicDeRham.sections E U := by
  have h (x : X) (hx : x ∈ U) :
      RegularAt (representative fun y ↦ covectorEquiv E (s y)) x ↔
        HolomorphicDeRham.RegularAt (HolomorphicDeRham.representative s) x := by
    have he : representative (fun y ↦ covectorEquiv E (s y)) =ᶠ[𝓝 x]
        fun y ↦ covectorEquiv E (HolomorphicDeRham.representative s y) :=
      representative_eventuallyEq (fun y ↦ by
        rw [HolomorphicDeRham.representative_apply _ y.property]) hx
    exact ⟨fun hr ↦ (regularAt_covectorEquiv _).mp (hr.congr he),
      fun hr ↦ ((regularAt_covectorEquiv _).mpr hr).congr he.symm⟩
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦ h x hx

/-- The two modules of sections, with equal values on tangent vectors. -/
@[expose] def oneSectionsEquiv (U : Opens X) :
    HolomorphicDeRham.sections E U ≃ₗ[HolomorphicFunction E U] sections E 1 U where
  toFun s := ⟨fun y ↦ covectorEquiv E (s.val y),(mem_sections_covectorEquiv s.val).mpr s.property⟩
  invFun t := ⟨fun y ↦ (covectorEquiv E).symm (t.val y),by
    apply (mem_sections_covectorEquiv _).mp
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using t.property⟩
  left_inv s := Subtype.ext (funext fun y ↦ (covectorEquiv E).symm_apply_apply (s.val y))
  right_inv t := Subtype.ext (funext fun y ↦ (covectorEquiv E).apply_symm_apply (t.val y))
  map_add' s t := Subtype.ext (funext fun y ↦ map_add (covectorEquiv E) (s.val y) (t.val y))
  map_smul' g s := Subtype.ext (funext fun y ↦ map_smul (covectorEquiv E) (g y) (s.val y))

/-- The comparison evaluates a covector on the single entry of a one-tuple. -/
theorem oneSectionsEquiv_apply (U : Opens X) (s : HolomorphicDeRham.sections E U)
    (x : U) (v : Fin 1 → E) : (oneSectionsEquiv U s).val x v = s.val x (v 0) := rfl

/-- The inverse comparison evaluates a one-form on the constant one-tuple. -/
theorem oneSectionsEquiv_symm_apply (U : Opens X) (t : sections E 1 U)
    (x : U) (v : E) : ((oneSectionsEquiv U).symm t).val x v = t.val x (fun _ ↦ v) := rfl

variable (E X) in
/-- The sheaf of forms of degree one is the holomorphic cotangent sheaf. -/
@[expose] def oneIso : HolomorphicDeRham.cotangent E X ≅ moduleSheaf E X 1 :=
  (SheafOfModules.forget _).preimageIso (PresheafOfModules.isoMk
    (fun V ↦ (oneSectionsEquiv (E := E) V.unop).toModuleIso)
    (by intro A B f; ext; rfl))

/-- On an open set the sheaf map is the comparison of sections. -/
theorem oneIso_hom_app (U : Opens X) (s : HolomorphicDeRham.sections E U) :
    (oneIso E X).hom.val.app (op U) s = oneSectionsEquiv U s := by
  change (((SheafOfModules.forget _).map (oneIso E X).hom).app (op U)) s = _
  simp only [oneIso,Functor.preimageIso_hom,Functor.map_preimage]
  rfl

/-- On an open set the inverse sheaf map is the inverse comparison of sections. -/
theorem oneIso_inv_app (U : Opens X) (t : sections E 1 U) :
    (oneIso E X).inv.val.app (op U) t = (oneSectionsEquiv U).symm t := by
  change (((SheafOfModules.forget _).map (oneIso E X).inv).app (op U)) t = _
  simp only [oneIso,Functor.preimageIso_inv,Functor.map_preimage]
  rfl

end ComplexGeometry.HolomorphicForm
