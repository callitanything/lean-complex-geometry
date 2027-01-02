module

import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Tensor.Adjoint
public import ComplexGeometry.Divisor.Reduced.ReducedSection
import ComplexGeometry.LineBundle.Bundle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# Two sections separated on a reduced divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {d : finrank ℂ E = 2} {ι : Type*} {F : LineCocycle E X ι}
variable {κ : Type*} {A : LineCocycle E X κ}
  {u : F.sections} {S : Set X}

omit [ConnectedSpace X] in
theorem IsReducedSection.exists_ne_zero_on_of_jump (h : F.IsReducedSection u S)
    (hm : finrank ℂ (F.homLine A).sections + 1 < finrank ℂ A.sections) (x : X) :
    ∃ t : A.sections, t.val x = 0 ∧ ∃ y ∈ S, t.val y ≠ 0 := by
  let R : (F.homLine A).sections →ₗ[ℂ] A.sections :=
    { toFun := fun a ↦ Hom.mapSections a u
      map_add' := fun a b ↦ Subtype.ext (funext fun z ↦ add_mul (a.val z) (b.val z) (u.val z))
      map_smul' := fun r a ↦ Subtype.ext (funext fun z ↦ mul_assoc r (a.val z) (u.val z)) }
  let ev : A.sections →ₗ[ℂ] ℂ :=
    { toFun := fun t ↦ t.val x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  by_contra! hz
  have hle : LinearMap.ker ev ≤ LinearMap.range R := by
    intro t ht
    exact h.dividesSection_iff.mpr (hz t ht)
  have := A.finiteDimensional_sections
  have := (F.homLine A).finiteDimensional_sections
  have h₁ := (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le R)
  have h₂ := (LinearMap.range ev).finrank_le
  rw [finrank_self] at h₂
  have hr := ev.finrank_range_add_finrank_ker
  omega

omit [ConnectedSpace X] in
theorem IsReducedSection.exists_separated_on_of_jump (h : F.IsReducedSection u S)
    (hn : S.Nonempty) (hm : finrank ℂ A.sections + 1 < finrank ℂ (F.tensor A).sections) :
    ∃ (s t : (F.tensor A).sections) (x y : X), x ∈ S ∧ y ∈ S ∧
      s.val x ≠ 0 ∧ t.val x = 0 ∧ t.val y ≠ 0 := by
  rw [(F.tensorHomInsertion A).finrank_eq] at hm
  obtain ⟨a,_⟩ := hn
  obtain ⟨s,_,x,hx,hs⟩ := h.exists_ne_zero_on_of_jump hm a
  obtain ⟨t,ht,y,hy,ht'⟩ := h.exists_ne_zero_on_of_jump hm x
  exact ⟨s,t,x,y,hx,hy,hs,ht,ht'⟩

end ComplexGeometry.LineCocycle
