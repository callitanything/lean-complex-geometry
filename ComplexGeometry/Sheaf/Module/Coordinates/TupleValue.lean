module

import ComplexGeometry.Sheaf.Module.Coordinates.TupleRestriction
public import ComplexGeometry.Sheaf.Module.Coordinates.TupleCoordinates

/-!
# Evaluating the entries of a section in a finite frame
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V W Z : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

open scoped Classical in
/-- The coordinate on the common open, extended by zero elsewhere. -/
def IsFreeTuple.value (h : IsFreeTuple s) (t : onOpen N V) (x : X) (i : I) : ℂ :=
  if hx : x ∈ V ⊓ U then
    h.coeff inf_le_right (HolomorphicModule.restrict N (inf_le_left : V ⊓ U ≤ V) t) i ⟨x, hx⟩
  else 0

theorem IsFreeTuple.value_eq (h : IsFreeTuple s) (t : onOpen N V)
    (j : W ≤ V) (e : W ≤ U) (hx : x ∈ W) (i : I) :
    h.value t x i = h.coeff e (HolomorphicModule.restrict N j t) i ⟨x, hx⟩ := by
  have hi : W ≤ V ⊓ U := le_inf j e
  have hh := h.coeff_restrict (inf_le_right : V ⊓ U ≤ U) hi
    (HolomorphicModule.restrict N inf_le_left t) i
  rw [restrict_restrict] at hh
  rw [IsFreeTuple.value, dite_eq_left (hi hx)]
  exact (congrArg (fun g : HolomorphicFunction E W ↦ g ⟨x, hx⟩) hh).symm

theorem IsFreeTuple.contMDiffOn_value (h : IsFreeTuple s) (t : onOpen N V) (i : I) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun y ↦ h.value t y i) (↑V ∩ ↑U) := by
  let W := V ⊓ U
  have he : (fun y ↦ h.value t y i) ∘ (Subtype.val : W → X) =
      ⇑(h.coeff (inf_le_right : W ≤ U) (HolomorphicModule.restrict N inf_le_left t) i) :=
    funext fun y ↦ h.value_eq t inf_le_left inf_le_right y.property i
  intro y hy
  have hh : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞
      ((fun y ↦ h.value t y i) ∘ (Subtype.val : W → X)) (⟨y, hy⟩ : W) := by
    rw [he]
    exact (ContMDiffMap.contMDiff _).contMDiffAt
  exact ((contMDiffAt_subtype_iff (f := fun y ↦ h.value t y i) (x := (⟨y, hy⟩ : W))).mp hh).contMDiffWithinAt

theorem IsFreeTuple.value_restrict (h : IsFreeTuple s) (t : onOpen N V) (j : W ≤ V)
    (hU : x ∈ U) (hW : x ∈ W) :
    h.value (HolomorphicModule.restrict N j t) x = h.value t x := by
  funext i
  have hx : x ∈ W ⊓ U := ⟨hW, hU⟩
  rw [h.value_eq _ inf_le_left inf_le_right hx i, restrict_restrict,
    h.value_eq t (inf_le_left.trans j) inf_le_right hx i]

end HolomorphicModule

end ComplexGeometry
