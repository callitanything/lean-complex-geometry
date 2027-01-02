module

import ComplexGeometry.Topology.Map.Components.SeparateFiberComponent
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

/-!
# A clopen part of a restricted tube isolating one central component
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

open Topology TopologicalSpace

variable {X B : Type*} [TopologicalSpace X]
  [TopologicalSpace B] {p : X → B}

theorem exists_clopen_part_of_fiber [T2Space X] (hp : IsProperMap p) (x : X)
    [LocallyConnectedSpace ↥(p ⁻¹' {p x})] {N : Set X} (hN : IsOpen N)
    (hn : connectedComponentIn (p ⁻¹' {p x}) x ⊆ N) :
    ∃ D ∈ 𝓝 (p x), ∀ V : Opens B, p x ∈ V → (V : Set B) ⊆ D →
      ∃ U : Opens X, x ∈ U ∧ (U : Set X) ⊆ N ∧ (U : Set X) ⊆ p ⁻¹' (V : Set B) ∧
        IsClopen ((Subtype.val : fiberTube hp.continuous V → X) ⁻¹' (U : Set X)) ∧
        (U : Set X) ∩ p ⁻¹' {p x} = connectedComponentIn (p ⁻¹' {p x}) x := by
  obtain ⟨A,W,hA,hW,hd,hAN,he,hnear⟩ := exists_separation_fiber_component hp x hN hn
  refine ⟨{b | p ⁻¹' {b} ⊆ A ∪ W},hnear,fun V hxV hV ↦ ?_⟩
  let U : Opens X := ⟨A ∩ p ⁻¹' (V : Set B),hA.inter (V.isOpen.preimage hp.continuous)⟩
  have hxA : x ∈ A ∩ p ⁻¹' {p x} := by rw [he]; exact mem_connectedComponentIn rfl
  refine ⟨U,⟨hxA.1,hxV⟩,inter_subset_left.trans hAN,inter_subset_right,
    ⟨?_,U.isOpen.preimage continuous_subtypeVal⟩,?_⟩
  · apply isOpen_compl_iff.mp
    have hh : ((Subtype.val : fiberTube hp.continuous V → X) ⁻¹' (U : Set X))ᶜ =
        Subtype.val ⁻¹' W := by
      ext y
      have hy : y.val ∈ A ∪ W := hV y.property (show y.val ∈ p ⁻¹' {p y.val} from rfl)
      exact ⟨fun hu ↦ hy.resolve_left fun ha ↦ hu ⟨ha,y.property⟩,
        fun hw hu ↦ Set.disjoint_left.mp hd hu.1 hw⟩
    rw [hh]
    exact hW.preimage continuous_subtypeVal
  · rw [← he]
    refine Subset.antisymm (fun _ h ↦ ⟨h.1.1,h.2⟩) ?_
    intro y hy
    have hyV : p y ∈ V := by rw [show p y = p x from hy.2]; exact hxV
    exact ⟨⟨hy.1,hyV⟩,hy.2⟩

variable (hp : Continuous p) {U : Opens X} {V : Opens B}
  (hs : (U : Set X) ⊆ p ⁻¹' (V : Set B))
  (hc : IsClopen ((Subtype.val : fiberTube hp V → X) ⁻¹' (U : Set X)))

include hc hs

theorem isProperMap_clopen_part (hpr : IsProperMap p) :
    IsProperMap (MapsTo.restrict p U V (show MapsTo p U V from hs)) :=
  (isProperMap_tubeProjection hp hpr V).comp
    (IsClosedEmbedding.inclusion hs hc.isClosed).isProperMap

theorem fiber_component_subset_clopen_part {x : X} (hx : x ∈ U) :
    connectedComponentIn (p ⁻¹' {p x}) x ⊆ (U : Set X) := by
  have hsub : p ⁻¹' {p x} ⊆ (fiberTube hp V : Set X) := by
    intro y hy
    change p y ∈ V
    rw [show p y = p x from hy]
    exact hs hx
  have hxT : x ∈ fiberTube hp V := hs hx
  apply (connectedComponentIn_mono x hsub).trans
  rw [connectedComponentIn_eq_image hxT]
  exact image_subset_iff.mpr (hc.connectedComponent_subset (show (⟨x,hxT⟩ : fiberTube hp V) ∈
    Subtype.val ⁻¹' (U : Set X) from hx))

end ComplexGeometry
