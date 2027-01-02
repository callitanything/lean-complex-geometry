module

public import ComplexGeometry.Sheaf.DirectImage.Determinant.GlobalTupleIndependence
public import ComplexGeometry.Sheaf.DirectImage.Determinant.GlobalTupleSpan
public import ComplexGeometry.Sheaf.Cohomology.CohomologyZero
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple

/-!
# Global frames on compact connected bases give bases of global sections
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
  [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [ConnectedSpace X]
  {I : Type} [Fintype I] {v : I → moduleCohomology N 0}

/-- The basis of degree zero cohomology given by a global frame. -/
def IsFreeTuple.globalBasis
    (h : IsFreeTuple (fun i ↦ moduleCohomologyZero N (v i))) :
    Module.Basis I ℂ (moduleCohomology N 0) := by
  classical
  apply Module.Basis.mk h.linearIndependent_classes
  intro t _
  obtain ⟨c, hc⟩ := h.exists_linearCombination t
  rw [← hc]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, rfl⟩)

theorem IsFreeTuple.globalBasis_apply
    (h : IsFreeTuple (fun i ↦ moduleCohomologyZero N (v i))) (i : I) :
    h.globalBasis i = v i := by
  classical
  simp [globalBasis]

theorem IsFreeTuple.finrank_eq_card
    (h : IsFreeTuple (fun i ↦ moduleCohomologyZero N (v i))) :
    Module.finrank ℂ (moduleCohomology N 0) = Fintype.card I := by
  exact Module.finrank_eq_card_basis h.globalBasis

end HolomorphicModule

end ComplexGeometry
