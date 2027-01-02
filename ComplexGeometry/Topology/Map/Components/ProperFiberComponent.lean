module

public import ComplexGeometry.Topology.Map.Components.FiberComponentSpace
import ComplexGeometry.Topology.Map.Components.ClopenTube
import ComplexGeometry.Topology.Excision.ProperCollapse
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import Mathlib.Topology.Maps.Proper.Basic
import ComplexGeometry.Topology.Map.Components.SeparateFiberComponent

/-!
# Properness and separation for the space of fiber components
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

open Topology TopologicalSpace

namespace FiberComponentSpace

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {p : X → B}

variable {U : Opens X} {V : Opens B} (hp : Continuous p)
  (hs : (U : Set X) ⊆ p ⁻¹' (V : Set B))
  (hc : IsClopen ((Subtype.val : fiberTube hp V → X) ⁻¹' (U : Set X)))

include hc hs in
theorem saturated_clopen_part : project p ⁻¹' (project p '' (U : Set X)) = (U : Set X) := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro y ⟨x,hx,he⟩
  exact fiber_component_subset_clopen_part hp hs hc hx ((project_eq_iff p).mp he.symm)

include hc hs in
private theorem isOpen_image_clopen_part : IsOpen (project p '' (U : Set X)) := by
  apply (isQuotientMap_project p).isOpen_preimage.mp
  rw [saturated_clopen_part hp hs hc]
  exact U.isOpen

variable [T2Space X] (hpr : IsProperMap p)
  (hl : ∀ b, LocallyConnectedSpace ↥(p ⁻¹' {b}))

include hpr hl

theorem isClosedMap_project : IsClosedMap (project p) := by
  intro S hS
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨x,rfl⟩ := surjective_project p z
  have hh : connectedComponentIn (p ⁻¹' {p x}) x ⊆ Sᶜ := by
    intro y hy hys
    exact hz ⟨y,hys,(project_eq_iff p).mpr hy⟩
  let := hl (p x)
  obtain ⟨D,hD,h⟩ := exists_clopen_part_of_fiber hpr x hS.isOpen_compl hh
  obtain ⟨A,hAD,hA,hxA⟩ := mem_nhds_iff.mp hD
  obtain ⟨W,hxW,hw,hs',hc',_⟩ := h ⟨A,hA⟩ hxA hAD
  refine mem_of_superset ((isOpen_image_clopen_part hpr.continuous hs' hc').mem_nhds
    ⟨x,hxW,rfl⟩) ?_
  rintro _ ⟨y,hy,rfl⟩ ⟨w,hws,he⟩
  exact hw (fiber_component_subset_clopen_part hpr.continuous hs' hc' hy
    ((project_eq_iff p).mp he)) hws

theorem isProperMap_project : IsProperMap (project p) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_project p,isClosedMap_project hpr hl,fun z ↦ ?_⟩
  obtain ⟨x,rfl⟩ := surjective_project p z
  rw [fiber_project]
  exact isCompact_fiber_component hpr x

theorem t2Space : T2Space (FiberComponentSpace p) :=
  t2Space_of_proper_surjective (isProperMap_project hpr hl) (surjective_project p)

omit hl [T2Space X] in
theorem isProperMap_base : IsProperMap (base p) :=
  isProperMap_of_comp_of_surj (continuous_project p) (continuous_base p hpr.continuous)
    hpr (surjective_project p)

end FiberComponentSpace

end ComplexGeometry
