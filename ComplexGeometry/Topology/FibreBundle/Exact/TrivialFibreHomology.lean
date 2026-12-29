module

public import ComplexGeometry.Topology.FibreBundle.Exact.ProductIntegralHomology

/-!
# Preservation of integral first homology for local products
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

theorem HasLocalProducts.bijective_firstHomology
    {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [PathConnectedSpace B]
    {p : C(X,B)} (h : HasLocalProducts p) (b : B)
    [PathConnectedSpace ↥(p ⁻¹' {b})] [Subsingleton (FirstHomology ↥(p ⁻¹' {b}))] :
    Bijective (FirstHomology.map p) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,h.surjective_firstHomology b⟩
  intro x hx
  obtain ⟨y,rfl⟩ := (h.exact_firstHomology b x).mp hx
  rw [Subsingleton.elim y 0,map_zero]

end ComplexGeometry
