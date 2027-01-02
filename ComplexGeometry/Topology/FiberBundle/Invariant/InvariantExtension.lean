module

import ComplexGeometry.Topology.FiberBundle.Invariant.InvariantOverlap
import ComplexGeometry.Topology.FiberBundle.LocalProduct.PlaneProducts
import ComplexGeometry.Topology.Homology.MayerVietoris.CoverFunctionals
public import ComplexGeometry.Topology.FiberBundle.Transport.FiberMonodromy
public import ComplexGeometry.Topology.Plane.PlaneCover
import ComplexGeometry.Topology.FiberBundle.Invariant.InvariantLifts
import ComplexGeometry.Topology.Homotopy.HomotopicMaps

/-!
# Extension of invariant periods from a fiber
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

namespace HasLocalProducts

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {a : B} [T2Space X] [CompactSpace ↥(p ⁻¹' {a})]
  (h : HasLocalProducts p) (D : PlaneCover a)

include D in
/-- Over two planes a degree-one period on the fiber extends to the total
space exactly when it is invariant under the fundamental group of the base. -/
theorem exists_extension_iff_mem_invariantPeriods
    (f : Module.Dual ℚ (RationalHomology ↥(p ⁻¹' {a}) 1)) :
    (∃ L : Module.Dual ℚ (RationalHomology X 1),
      L.comp (RationalHomology.map (ContinuousMap.subtypeVal (p ⁻¹' {a})) 1) = f) ↔
        f ∈ h.invariantPeriods a 1 := by
  constructor
  · rintro ⟨L, hL⟩
    rw [← hL]
    exact h.restriction_mem_invariantPeriods L
  · intro hf
    obtain ⟨t, ht⟩ := h.exists_product D.left D.mem_U
    obtain ⟨s, hs⟩ := h.exists_product D.right D.mem_V
    have hoU : IsOpen (p ⁻¹' D.U) := D.open_U.preimage p.continuous
    have hoV : IsOpen (p ⁻¹' D.V) := D.open_V.preimage p.continuous
    have hcover : p ⁻¹' D.U ∪ p ⁻¹' D.V = univ := by
      rw [← preimage_union, D.cover, preimage_univ]
    obtain ⟨L, hLU, hLV⟩ := RationalHomology.exists_functional_of_cover hoU hoV hcover 1
      (f.comp (RationalHomology.map t.coord 1)) (f.comp (RationalHomology.map s.coord 1))
      (h.invariant_on_overlap D hf t ht s hs)
    refine ⟨L, ?_⟩
    let k : C(↥(p ⁻¹' {a}), ↥(p ⁻¹' D.U)) := t.slice ⟨a, D.mem_U⟩
    have hinc : (ContinuousMap.subtypeVal (p ⁻¹' D.U)).comp k =
        ContinuousMap.subtypeVal (p ⁻¹' {a}) := by
      ext x
      exact ht x
    have hcoord : t.coord.comp k = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro x
      exact t.coord_slice ⟨a, D.mem_U⟩ x
    ext z
    change L (RationalHomology.map (ContinuousMap.subtypeVal (p ⁻¹' {a})) 1 z) = f z
    rw [← hinc, ← RationalHomology.map_comp_apply]
    have hh := DFunLike.congr_fun hLU (RationalHomology.map k 1 z)
    simp only [LinearMap.comp_apply] at hh
    rw [hh, RationalHomology.map_comp_apply, hcoord, RationalHomology.map_id]
    rfl

end HasLocalProducts

end ComplexGeometry
