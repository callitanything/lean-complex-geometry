module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous lifts of proper open maps through coverings
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

variable {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
  {r : X → Y} {q : Y → B}

theorem isOpenMap_lift_of_locally_injective
    (hr : Continuous r) (hq : Continuous q) (hi : IsLocallyInjective q)
    (ho : IsOpenMap (q ∘ r)) : IsOpenMap r := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨V,hV,hxV,hin⟩ := hi (r x)
  have hh := ho _ (hU.inter (hV.preimage hr))
  have hs : q (r x) ∈ (q ∘ r) '' (U ∩ r ⁻¹' V) := ⟨x,⟨hx,hxV⟩,rfl⟩
  filter_upwards [hV.mem_nhds hxV,hq.continuousAt.preimage_mem_nhds (hh.mem_nhds hs)] with y hy hym
  obtain ⟨z,⟨hz,hzV⟩,he⟩ := hym
  exact ⟨z,hz,hin hzV hy he⟩

theorem surjective_lift_of_proper_open [Nonempty X] [PreconnectedSpace Y] [T2Space Y]
    (hr : Continuous r) (hq : IsCoveringMap q)
    (hp : IsProperMap (q ∘ r)) (ho : IsOpenMap (q ∘ r)) : Surjective r := by
  have hc := isProperMap_of_comp_of_t2 hr hq.continuous hp
  have hu := isOpenMap_lift_of_locally_injective hr hq.continuous
    hq.isLocalHomeomorph.isLocallyInjective ho
  have he : IsClopen (range r) := ⟨hc.isClosedMap.isClosed_range,hu.isOpen_range⟩
  exact range_eq_univ.mp (he.eq_univ (range_nonempty _))

/-- In particular, the map on fundamental groups of a proper open map
cannot factor through a connected covering with infinitely many sheets. -/
theorem finite_fiber_of_fundamentalGroup_range_le [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [PreconnectedSpace Y] [T2Space Y]
    {p : C(X,B)} (hp : IsProperMap p) (ho : IsOpenMap p)
    (hq : IsCoveringMap q) {x : X} {y : Y} (he : q y = p x)
    (hl : (FundamentalGroup.map p x).range ≤
      (FundamentalGroup.mapOfEq ⟨q,hq.continuous⟩ he).range) :
    Finite {v : Y // q v = p x} := by
  obtain ⟨f,⟨_,hf⟩,_⟩ := hq.existsUnique_continuousMap_lifts_of_range_le he hl
  have hh : IsProperMap (q ∘ f) := hf.symm ▸ hp
  have hs := surjective_lift_of_proper_open f.continuous hq hh (by rw [hf]; exact ho)
  have hm := isProperMap_of_comp_of_surj f.continuous hq.continuous hh hs
  have hd := (hq (p x)).discreteTopology_fiber
  have hc := isCompact_iff_compactSpace.mp (hm.isCompact_preimage (isCompact_singleton (x := p x)))
  exact finite_of_compact_of_discrete (X := ↥(q ⁻¹' {p x}))

end ComplexGeometry
