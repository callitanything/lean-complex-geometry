module

public import ComplexGeometry.Topology.Plane.PlaneCover
import ComplexGeometry.Topology.FiberBundle.Exact.ProductDeformation
import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductComponents
import ComplexGeometry.Topology.FiberBundle.LocalProduct.PlaneProducts
import ComplexGeometry.Topology.Homotopy.HomotopicMaps
import ComplexGeometry.Topology.Homology.MayerVietoris.CoverFunctionals
public import Mathlib.Analysis.Convex.Contractible
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.NormalizedProduct

/-!
# The kernel of projection on degree-one homology
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

namespace FiberProductChart

variable {X B F K : Type} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace F] [TopologicalSpace K] {p : C(X, B)} {U V W : Set B}

/-- Inclusion of a tube over a contractible set has the same image on homology
as the normalized slice. -/
theorem exists_slice_of_tube [ContractibleSpace ↥U] {a : B} {ha : a ∈ U}
    (t : FiberProductChart p U ↥(p ⁻¹' {a})) (ht : t.IsNormalized ha)
    (n : ℕ) (z : RationalHomology ↥(p ⁻¹' U) n) :
    ∃ w : RationalHomology ↥(p ⁻¹' {a}) n,
      RationalHomology.map (ContinuousMap.subtypeVal (p ⁻¹' {a})) n w =
      RationalHomology.map (ContinuousMap.subtypeVal (p ⁻¹' U)) n z := by
  let i : C(↥(p ⁻¹' U), X) := ContinuousMap.subtypeVal _
  let j : C(↥(p ⁻¹' {a}), X) := ContinuousMap.subtypeVal _
  let s := t.slice ⟨a, ha⟩
  have hjs : i.comp s = j := by
    ext x
    exact ht x
  have hh := RationalHomology.map_eq_of_homotopic (t.homotopic_slice_coord ⟨a, ha⟩) n
  refine ⟨RationalHomology.map t.coord n z, ?_⟩
  calc
    RationalHomology.map j n (RationalHomology.map t.coord n z) =
        RationalHomology.map i n (RationalHomology.map s n (RationalHomology.map t.coord n z)) := by
          rw [← hjs, ← RationalHomology.map_comp_apply]
    _ = RationalHomology.map i n (RationalHomology.map (s.comp t.coord) n z) := by
          rw [← RationalHomology.map_comp_apply]
    _ = RationalHomology.map i n z := by
          rw [← hh, RationalHomology.map_id]
          rfl

end FiberProductChart

namespace HasLocalProducts

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {a : B} [T2Space X] [CompactSpace ↥(p ⁻¹' {a})]
  (h : HasLocalProducts p) (D : PlaneCover a)

include h D in
/-- Exactness on first homology for a two-plane cover with path connected
compact model fiber. -/
theorem mem_range_fiber_iff [PathConnectedSpace ↥(p ⁻¹' {a})] (z : RationalHomology X 1) :
    z ∈ LinearMap.range (RationalHomology.map (ContinuousMap.subtypeVal (p ⁻¹' {a})) 1) ↔
      RationalHomology.map p 1 z = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [RationalHomology.map_comp_apply]
    have hp : p.comp (ContinuousMap.subtypeVal (p ⁻¹' {a})) = ContinuousMap.const _ a := by
      ext x
      exact x.property
    rw [hp, RationalHomology.map_const_one]
    rfl
  · intro hz
    obtain ⟨t, ht⟩ := h.exists_product D.left D.mem_U
    obtain ⟨s, hs⟩ := h.exists_product D.right D.mem_V
    let : ContractibleSpace ↥D.U := D.left.contractibleSpace
    let : ContractibleSpace ↥D.V := D.right.contractibleSpace
    have hcover : (p ⁻¹' D.U) ∪ (p ⁻¹' D.V) = univ := by
      rw [← preimage_union, D.cover, preimage_univ]
    have hi : Function.Injective (RationalHomology.map
        (p.restrictPreimage (D.U ∩ D.V)) 0) :=
      t.injective_projection_zero inter_subset_left
    obtain ⟨u, v, huv⟩ := RationalHomology.exists_sum_of_map_eq_zero
      (D.open_U.preimage p.continuous) (D.open_V.preimage p.continuous) hcover
      D.open_U D.open_V D.cover p (fun _ hx ↦ hx) (fun _ hx ↦ hx) hi z hz
    obtain ⟨wu, hwu⟩ := t.exists_slice_of_tube ht 1 u
    obtain ⟨wv, hwv⟩ := s.exists_slice_of_tube hs 1 v
    refine ⟨wu + wv, ?_⟩
    rw [map_add, hwu, hwv]
    exact huv

end HasLocalProducts

end ComplexGeometry
