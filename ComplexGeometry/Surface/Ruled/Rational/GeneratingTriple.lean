module

public import ComplexGeometry.Surface.ProjectivePlane.ThreeSections
public import ComplexGeometry.LineBundle.Tensor.Map
public import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection

/-!
# Three generating sections from a pair with disjoint zeros
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
variable {ι κ : Type} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

theorem exists_generating_triple (u v : L.Hom K) (huv : ∀ x, u.val x ≠ 0 ∨ v.val x ≠ 0)
    (he : commonZeros s t = ∅) :
    ∃ b : Fin 3 → K.sections, ∀ x, (fun j ↦ (b j).val x) ≠ 0 := by
  refine ⟨![u.mapSections s, v.mapSections s, t], ?_⟩
  intro x hx
  have hz : t.val x = 0 := congrFun hx 2
  have hs : s.val x ≠ 0 := fun h ↦
    (Set.notMem_empty x) (he ▸ (show x ∈ commonZeros s t from ⟨h,hz⟩))
  rcases huv x with hu | hv
  · exact mul_ne_zero hu hs (congrFun hx 0)
  · exact mul_ne_zero hv hs (congrFun hx 1)

end ComplexGeometry.LineCocycle
