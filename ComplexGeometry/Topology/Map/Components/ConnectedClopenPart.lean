module

import ComplexGeometry.Topology.Map.Components.ClopenTube
import ComplexGeometry.Topology.Map.Connected.OneConnectedFiber
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The connected part of a tube over a connected neighborhood
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

open Topology TopologicalSpace

variable {X B : Type*} [TopologicalSpace X]
  [TopologicalSpace B] {p : X → B}

variable {U : Opens X} {V : Opens B} (hs : (U : Set X) ⊆ p ⁻¹' (V : Set B))

theorem isOpenMap_part (ho : IsOpenMap p) :
    IsOpenMap (MapsTo.restrict p U V (show MapsTo p U V from hs)) :=
  (ho.comp U.isOpen.isOpenMap_subtypeVal).codRestrict _

theorem isConnected_central_part {x : X} (hx : x ∈ U)
    (he : (U : Set X) ∩ p ⁻¹' {p x} = connectedComponentIn (p ⁻¹' {p x}) x) :
    IsConnected (MapsTo.restrict p U V (show MapsTo p U V from hs) ⁻¹' {(⟨p x,hs hx⟩ : V)}) := by
  let f := MapsTo.restrict p U V (show MapsTo p U V from hs)
  let b : V := ⟨p x,hs hx⟩
  have hh : (Subtype.val : U → X) '' (f ⁻¹' {b}) = (U : Set X) ∩ p ⁻¹' {p x} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,congrArg Subtype.val (show f z = b from hz)⟩
    · exact fun hy ↦ ⟨⟨y,hy.1⟩,Subtype.ext hy.2,rfl⟩
  refine ⟨⟨⟨x,hx⟩,rfl⟩,IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
  change IsPreconnected ((Subtype.val : U → X) '' (f ⁻¹' {b}))
  rw [hh,he]
  exact isPreconnected_connectedComponentIn

theorem connected_clopen_part [PreconnectedSpace V] {x : X} (hx : x ∈ U)
    (hp : IsProperMap p) (ho : IsOpenMap p)
    (hc : IsClopen ((Subtype.val : fiberTube hp.continuous V → X) ⁻¹' (U : Set X)))
    (he : (U : Set X) ∩ p ⁻¹' {p x} = connectedComponentIn (p ⁻¹' {p x}) x) :
    ConnectedSpace U ∧ Surjective (MapsTo.restrict p U V (show MapsTo p U V from hs)) := by
  let f := MapsTo.restrict p U V (show MapsTo p U V from hs)
  have hf : IsOpenMap f := isOpenMap_part hs ho
  have hpr : IsProperMap f := isProperMap_clopen_part hp.continuous hs hc hp
  have hk := isConnected_central_part hs hx he
  have : PreconnectedSpace U := preconnectedSpace_of_preconnected_superset_fiber hf
    hpr.isClosedMap _ Subset.rfl hk.isPreconnected
  have hcl : IsClopen (range f) := ⟨hpr.isClosedMap.isClosed_range,hf.isOpen_range⟩
  exact ⟨⟨⟨⟨x,hx⟩⟩⟩,range_eq_univ.mp (hcl.eq_univ ⟨_,⟨x,hx⟩,rfl⟩)⟩

end ComplexGeometry
