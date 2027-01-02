module

public import ComplexGeometry.Topology.Plane.PlaneCover
import ComplexGeometry.Topology.FiberBundle.Invariant.InvariantLifts
import ComplexGeometry.Topology.FiberBundle.Exact.ProductPath
import ComplexGeometry.Topology.FiberBundle.Exact.ProductDeformation
import ComplexGeometry.Topology.Cohomology.Rational.ConnectedTests
public import Mathlib.Analysis.Convex.Contractible
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.NormalizedProduct
public import ComplexGeometry.Topology.FiberBundle.Transport.FiberMonodromy
import ComplexGeometry.Topology.Homotopy.HomotopicMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Compatibility of invariant periods on an intersection of two products
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

namespace HasLocalProducts

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {a : B} [T2Space X] [CompactSpace ↥(p ⁻¹' {a})]
  (h : HasLocalProducts p) (D : PlaneCover a)

/-- The functionals given by the two charts agree on the full intersection.
No connectedness assumption on that intersection is required. -/
theorem invariant_on_overlap {f : Module.Dual ℚ (RationalHomology ↥(p ⁻¹' {a}) 1)}
    (hf : f ∈ h.invariantPeriods a 1)
    (t : FiberProductChart p D.U ↥(p ⁻¹' {a})) (ht : t.IsNormalized D.mem_U)
    (s : FiberProductChart p D.V ↥(p ⁻¹' {a})) (hs : s.IsNormalized D.mem_V) :
    (f.comp (RationalHomology.map t.coord 1)).comp
      (RationalHomology.map (ContinuousMap.inclusion
        (inter_subset_left : p ⁻¹' D.U ∩ p ⁻¹' D.V ⊆ p ⁻¹' D.U)) 1) =
    (f.comp (RationalHomology.map s.coord 1)).comp
      (RationalHomology.map (ContinuousMap.inclusion
        (inter_subset_right : p ⁻¹' D.U ∩ p ⁻¹' D.V ⊆ p ⁻¹' D.V)) 1) := by
  let : ContractibleSpace ↥D.U := D.left.contractibleSpace
  let : ContractibleSpace ↥D.V := D.right.contractibleSpace
  let : PathConnectedSpace ↥D.U := inferInstance
  let : PathConnectedSpace ↥D.V := inferInstance
  let W : Set B := D.U ∩ D.V
  let α : C(↥(p ⁻¹' D.U ∩ p ⁻¹' D.V), ↥(p ⁻¹' D.U)) :=
    ContinuousMap.inclusion inter_subset_left
  let β : C(↥(p ⁻¹' D.U ∩ p ⁻¹' D.V), ↥(p ⁻¹' D.V)) :=
    ContinuousMap.inclusion inter_subset_right
  apply RationalHomology.ext_on_connected
  intro K _ _ u
  let j : C(K, ↥(p ⁻¹' W)) := ⟨fun k ↦ ⟨(u k).val, (u k).property⟩,
    (continuous_subtypeVal.comp u.continuous).subtype_mk _⟩
  let π : C(K, ↥W) := (p.restrictPreimage W).comp j
  obtain ⟨y, hy⟩ := D.contract π
  obtain ⟨v, hv, hvp⟩ := t.homotopic_into_fiber (W := W) inter_subset_left j y hy
  let v' : C(K, ↥(p ⁻¹' D.U ∩ p ⁻¹' D.V)) :=
    ⟨fun k ↦ ⟨(v k).val, (v k).property⟩, (continuous_subtypeVal.comp v.continuous).subtype_mk _⟩
  have hu : u.Homotopic v' := by
    exact hv
  let vt : C(K, ↥(p ⁻¹' D.U)) := α.comp v'
  let vs : C(K, ↥(p ⁻¹' D.V)) := β.comp v'
  have hvt : ∀ k, p (vt k).val = y.val := hvp
  have hvs : ∀ k, p (vs k).val = y.val := hvp
  obtain ⟨γ, H, hγ, hγ0, hγ1⟩ := t.exists_coordinate_lift ht y.property.1 vt hvt
  obtain ⟨δ, G, hδ, hδ0, hδ1⟩ := s.exists_coordinate_lift hs y.property.2 vs hvs
  have hcompare := h.invariant_on_lifts hf γ δ (t.coord.comp vt) (s.coord.comp vs) H G
    hγ hδ hγ0 hδ0 (fun k ↦ (hγ1 k).trans (hδ1 k).symm)
  have hmap := RationalHomology.map_eq_of_homotopic hu 1
  calc
    ((f.comp (RationalHomology.map t.coord 1)).comp (RationalHomology.map α 1)).comp
        (RationalHomology.map u 1) =
      f.comp (RationalHomology.map (t.coord.comp vt) 1) := by
        rw [hmap, LinearMap.comp_assoc, LinearMap.comp_assoc,
          RationalHomology.map_comp, RationalHomology.map_comp]
    _ = f.comp (RationalHomology.map (s.coord.comp vs) 1) := hcompare
    _ = ((f.comp (RationalHomology.map s.coord 1)).comp (RationalHomology.map β 1)).comp
        (RationalHomology.map u 1) := by
        rw [hmap, LinearMap.comp_assoc, LinearMap.comp_assoc,
          RationalHomology.map_comp, RationalHomology.map_comp]

end HasLocalProducts

end ComplexGeometry
