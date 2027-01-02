module

public import ComplexGeometry.Sheaf.HolomorphicForm.Basic
import ComplexGeometry.Manifold.Germ.ScalarGerm

/-!
# Holomorphic forms of degree zero and the structure sheaf

A form without arguments is its value.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicForm

open HolomorphicDeRham (representative representative_apply representative_eventuallyEq)

open CategoryTheory Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A number as an alternating form without arguments. -/
@[expose] def scalarEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ℂ ≃L[ℂ] (E [⋀^Fin 0]→L[ℂ] ℂ) :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ E ℂ (Fin 0)).toContinuousLinearEquiv

/-- The form associated to a scalar takes that scalar as its value. -/
theorem scalarEquiv_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℂ)
    (v : Fin 0 → E) : scalarEquiv E c v = c := rfl

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U : Opens X} {x : X}

private theorem regularAt_scalarEquiv (f : X → ℂ) :
    RegularAt (fun y ↦ scalarEquiv E (f y)) x ↔ ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x := by
  have h : inFrame (fun y ↦ scalarEquiv E (f y)) x = scalarEquiv E ∘ f := by
    funext y
    ext v
    rfl
  unfold RegularAt
  rw [h]
  exact contMDiffAt_equiv_comp_iff (scalarEquiv E)

theorem scalar_mem_sections (g : HolomorphicFunction E U) :
    (fun y ↦ scalarEquiv E (g y)) ∈ sections E 0 U := fun x hx ↦
  ((regularAt_scalarEquiv _).mpr (holomorphicGerms.contMDiffAt_extend g hx)).congr
    (representative_eventuallyEq (fun y ↦ by
      rw [holomorphicGerms.extend_apply _ y.property]) hx).symm

/-- The value of a form of degree zero is a holomorphic function. -/
@[expose] def scalarValue (s : sections E 0 U) : HolomorphicFunction E U :=
  ⟨fun y ↦ (scalarEquiv E).symm (s.val y),fun y ↦ by
    let f : X → ℂ := fun z ↦ (scalarEquiv E).symm (representative s.val z)
    have hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y.val :=
      (regularAt_scalarEquiv f).mp ((regular s y.property).congr
        (Eventually.of_forall fun z ↦ ((scalarEquiv E).apply_symm_apply _).symm))
    apply ((contMDiffAt_subtype_iff (x := y)).mpr hf).congr_of_eventuallyEq
    exact Eventually.of_forall fun z ↦ by
      change _ = (scalarEquiv E).symm (representative s.val z.val)
      rw [representative_apply _ z.property]⟩

/-- Holomorphic functions and forms of degree zero, with equal values. -/
@[expose] def zeroSectionsEquiv (U : Opens X) :
    HolomorphicFunction E U ≃ₗ[HolomorphicFunction E U] sections E 0 U where
  toFun g := ⟨_,scalar_mem_sections g⟩
  invFun := scalarValue
  left_inv g := ContMDiffMap.ext fun y ↦ (scalarEquiv E).symm_apply_apply (g y)
  right_inv s := Subtype.ext (funext fun y ↦ (scalarEquiv E).apply_symm_apply (s.val y))
  map_add' g h := Subtype.ext (funext fun y ↦ map_add (scalarEquiv E) (g y) (h y))
  map_smul' g h := Subtype.ext (funext fun y ↦ map_smul (scalarEquiv E) (g y) (h y))

variable (E X) in
/-- The sheaf of forms of degree zero is the structure sheaf. -/
@[expose] def zeroIso : SheafOfModules.unit (holomorphicStructureSheaf E X) ≅ moduleSheaf E X 0 :=
  (SheafOfModules.forget _).preimageIso (PresheafOfModules.isoMk
    (fun V ↦ (zeroSectionsEquiv (E := E) V.unop).toModuleIso)
    (by intro A B f; ext; rfl))

/-- On an open set the degree-zero sheaf map is the comparison of sections. -/
theorem zeroIso_hom_app (U : Opens X) (g : HolomorphicFunction E U) :
    (zeroIso E X).hom.val.app (op U) g = zeroSectionsEquiv U g := by
  change (((SheafOfModules.forget _).map (zeroIso E X).hom).app (op U)) g = _
  simp only [zeroIso,Functor.preimageIso_hom,Functor.map_preimage]
  rfl

/-- On an open set the inverse degree-zero map is the inverse comparison of sections. -/
theorem zeroIso_inv_app (U : Opens X) (s : sections E 0 U) :
    (zeroIso E X).inv.val.app (op U) s = (zeroSectionsEquiv U).symm s := by
  change (((SheafOfModules.forget _).map (zeroIso E X).inv).app (op U)) s = _
  simp only [zeroIso,Functor.preimageIso_inv,Functor.map_preimage]
  rfl

end ComplexGeometry.HolomorphicForm
