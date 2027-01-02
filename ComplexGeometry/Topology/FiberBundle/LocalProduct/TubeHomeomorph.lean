module

public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Fibers of a product over an open set
-/

@[expose] public noncomputable section

open Set TopologicalSpace

namespace ComplexGeometry

variable {X B T : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace T]
  {p : X → B} (hp : Continuous p) {U : Opens B}

def tubeFiberHomeomorph (b : U) :
    ↥(p ⁻¹' {b.val}) ≃ₜ ↥(tubeProjection hp U ⁻¹' {b}) where
  toFun x := ⟨⟨x.val,show p x.val ∈ U by
    rw [show p x.val = b.val from x.property]
    exact b.property⟩,Subtype.ext x.property⟩
  invFun x := ⟨x.val.val,congrArg Subtype.val x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

def fiberHomeomorphOfProduct (e : X ≃ₜ B × T) (he : ∀ x, (e x).1 = p x) (b : B) :
    ↥(p ⁻¹' {b}) ≃ₜ T where
  toFun x := (e x.val).2
  invFun z := ⟨e.symm (b,z), (he _).symm.trans (congrArg Prod.fst (e.apply_symm_apply (b,z)))⟩
  left_inv x := Subtype.ext ((congrArg e.symm
    (show (b,(e x.val).2) = e x.val from
      Prod.ext ((he x.val).trans x.property).symm rfl)).trans (e.symm_apply_apply x.val))
  right_inv z := congrArg Prod.snd (e.apply_symm_apply (b,z))
  continuous_toFun := (e.continuous.comp continuous_subtypeVal).snd
  continuous_invFun :=
    (e.symm.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _

def fiberHomeomorphOfTubeProduct (e : fiberTube hp U ≃ₜ U × T)
    (he : ∀ x, (e x).1 = tubeProjection hp U x) (b : U) : ↥(p ⁻¹' {b.val}) ≃ₜ T :=
  (tubeFiberHomeomorph hp b).trans (fiberHomeomorphOfProduct e he b)

end ComplexGeometry
