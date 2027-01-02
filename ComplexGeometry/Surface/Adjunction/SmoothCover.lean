module

import ComplexGeometry.Divisor.Component.ComponentDivision
public import ComplexGeometry.Surface.Adjunction.RiemannRochSubgroup
import ComplexGeometry.AnalyticSet.Smooth.SmoothComponents
import ComplexGeometry.Divisor.Reduced.SmoothSupportCurve

/-!
# Divisor classes supported by finitely many smooth connected curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

/-- The curves need not be disjoint and the section need not be reduced. -/
def HasSmoothCurveCover (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] (S : Set X) : Prop :=
  ∃ T : Finset (Set X), (∀ C ∈ T, IsConnected C ∧ IsSmoothHypersurface ℂ E C) ∧
    S ⊆ ⋃ C ∈ T, C

theorem IsSmoothHypersurface.hasSmoothCurveCover {E X : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    [CompactSpace X] {S : Set X} (h : IsSmoothHypersurface ℂ E S) :
    HasSmoothCurveCover E S := by
  obtain ⟨T,ht,he⟩ := h.finite_connected_cover h.closed.isCompact
  exact ⟨T,ht,he.subset⟩

open Module
universe u

namespace LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (G : Submonoid (PicardGroup E X))
  {ι : Type u} {L : LineCocycle E X ι} {s : L.sections}

theorem mem_monoid_of_smooth_cover
    (hG : ∀ (C : Set X), IsConnected C → ∀ hC : IsSmoothHypersurface ℂ E C,
      (hC.line).picardClass ∈ G)
    (hd : Dense {x | s.val x ≠ 0}) (hz : HasSmoothCurveCover E {x | s.val x = 0}) :
    L.picardClass ∈ G := by
  classical
  obtain ⟨T,hT,hs⟩ := hz
  induction T using Finset.induction_on generalizing ι L s with
  | empty =>
    have ht : L.IsTrivial := by
      refine ⟨s,fun x hx ↦ ?_⟩
      simpa using hs hx
    rw [L.picardClass_eq_one_iff.mpr ht]
    exact G.one_mem
  | @insert C T _ ih =>
    have hc := hT C (Finset.mem_insert_self _ _)
    have hv := fun B (hb : B ∈ T) ↦ hT B (Finset.mem_insert_of_mem hb)
    have ht : IsClosed (⋃ B ∈ T, B) := isClosed_biUnion_finset (fun B h ↦ (hv B h).2.closed)
    rw [Finset.set_biUnion_insert] at hs
    exact mem_monoid_of_adjoin_curve G ht hc.1 hc.2 (hG C hc.1 hc.2)
      (fun h h' ↦ ih h hv h') hd hs

theorem mem_riemannRochSubgroup_of_smooth_cover (h : finrank ℂ E = 2)
    (hd : Dense {x | s.val x ≠ 0}) (hz : HasSmoothCurveCover E {x | s.val x = 0}) :
    L.picardClass ∈ PicardGroup.riemannRochSubgroup h := by
  exact mem_monoid_of_smooth_cover (PicardGroup.riemannRochSubgroup h).toSubmonoid
    (fun _ hc hC ↦ hC.line_mem_riemannRochSubgroup h hc) hd hz

end LineCocycle

end ComplexGeometry
