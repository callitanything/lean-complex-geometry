module

import ComplexGeometry.Fibration.Plane.OnePuncture
public import ComplexGeometry.Topology.Plane.PlaneCover
public import Mathlib.Analysis.Complex.Basic
import ComplexGeometry.Fibration.Plane.PunctureCover
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify

/-!
# Plane covers of an open disc and of its punctured disc
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type} [TopologicalSpace B] {U W : Opens B} (e : ↥U ≃ₜ ℂ) (b : U)

include e

theorem nonempty_planeCover_disc : Nonempty (PlaneCover b) := by
  let k : ↥U ≃ₜ ↥((∅ : Set ℂ)ᶜ) :=
    e.trans ((Homeomorph.Set.univ ℂ).symm.trans (Homeomorph.setCongr (by simp)))
  exact PlaneCover.nonempty_of_homeomorph k b (nonempty_planeCover_complex (Set.finite_empty) (k b))

theorem nonempty_planeCover_puncturedDisc
    (hw : ∀ y, y ∈ W ↔ y ∈ U ∧ y ≠ b.val) (a : W) :
    Nonempty (PlaneCover a) := by
  let V : Opens U := ⟨{y : U | y.val ∈ W}, W.isOpen.preimage continuous_subtypeVal⟩
  have hv : ∀ y : U, y ∈ V ↔ y ≠ b := by
    intro y
    change y.val ∈ W ↔ y ≠ b
    rw [hw]
    simp only [y.property, true_and]
    exact ⟨fun h he ↦ h (congrArg Subtype.val he), fun h he ↦ h (Subtype.ext he)⟩
  let k : W ≃ₜ V := {
    toFun := fun y ↦ ⟨⟨y.val, ((hw y.val).mp y.property).1⟩, y.property⟩
    invFun := fun y ↦ ⟨y.val.val, y.property⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
    continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }
  exact PlaneCover.nonempty_of_homeomorph k a (nonempty_planeCover_one_puncture e b hv (k a))

end ComplexGeometry
