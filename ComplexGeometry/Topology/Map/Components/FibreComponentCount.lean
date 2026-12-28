module

public import ComplexGeometry.Topology.Map.Components.FibreComponentSpace
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fibres of the second map in the component factorisation
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

open Topology TopologicalSpace

namespace FibreComponentSpace

variable {X B : Type*} [TopologicalSpace X]

variable (p : X → B) (b : B)

theorem project_eq_on_fibre (x y : ↥(p ⁻¹' {b})) :
    project p x.val = project p y.val ↔ ConnectedComponents.mk x = ConnectedComponents.mk y := by
  rw [project_eq_iff,show p y.val = b from y.property,connectedComponentIn_eq_image y.property,
    ConnectedComponents.coe_eq_coe']
  exact ⟨fun ⟨_,hz,he⟩ ↦ Subtype.val_injective he ▸ hz,
    fun h ↦ ⟨x,h,rfl⟩⟩

def componentMap : ConnectedComponents ↥(p ⁻¹' {b}) → ↥(base p ⁻¹' {b}) :=
  Quotient.lift (fun x : ↥(p ⁻¹' {b}) ↦
    (⟨project p x.val,x.property⟩ : ↥(base p ⁻¹' {b}))) fun x y h ↦
      Subtype.ext ((project_eq_on_fibre p b x y).mpr (Quotient.sound h))

@[simp] theorem componentMap_mk (x : ↥(p ⁻¹' {b})) :
    (componentMap p b (ConnectedComponents.mk x)).val = project p x.val := rfl

theorem bijective_componentMap : Bijective (componentMap p b) := by
  constructor
  · intro c d he
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe d
    exact (project_eq_on_fibre p b x y).mp (congrArg Subtype.val he)
  · rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := surjective_project p z
    exact ⟨ConnectedComponents.mk (⟨x,hz⟩ : ↥(p ⁻¹' {b})),rfl⟩

theorem card_fibre_base :
    Nat.card ↥(base p ⁻¹' {b}) = Nat.card (ConnectedComponents ↥(p ⁻¹' {b})) :=
  (Nat.card_congr (Equiv.ofBijective _ (bijective_componentMap p b))).symm

theorem finite_fibre_base [TopologicalSpace B] (hp : IsProperMap p) [LocallyConnectedSpace ↥(p ⁻¹' {b})] :
    (base p ⁻¹' {b}).Finite := by
  have := isCompact_iff_compactSpace.mp (hp.isCompact_preimage (isCompact_singleton (x := b)))
  exact Finite.of_surjective _ (bijective_componentMap p b).surjective

end FibreComponentSpace

end ComplexGeometry
