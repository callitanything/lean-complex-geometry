module

public import ComplexGeometry.Surface.Blowup.Chart.LocalCoordinates

/-!
# Transition on the overlap including points of the exceptional curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

namespace PointBlowup

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)

variable {p : PointBlowup e a}

theorem mem_coord_true_iff (h : p ∈ (coord e a false).source) :
    p ∈ (coord e a true).source ↔ (coord e a false p).2 ≠ 0 := by
  have he : (↑(affine p.direction) : RiemannSphere) = p.direction := by
    rw [← affine_symm]
    exact affine.left_inv h.2
  have ht : p.direction ∈ atInfinity.source ↔ affine p.direction ≠ 0 := by
    rw [mem_atInfinity_source]
    constructor
    · intro hn hz
      exact hn (he.symm.trans (congrArg (fun z : ℂ ↦ (↑z : RiemannSphere)) hz))
    · intro hn hz
      exact hn (hz ▸ affine_coe 0)
  exact ⟨fun h' ↦ ht.mp h'.2,fun hz ↦ ⟨h.1,ht.mpr hz⟩⟩

theorem coord_true_of_mem_false (h : p ∈ (coord e a false).source) :
    coord e a true p = ((coord e a false p).1 * (coord e a false p).2,
      (coord e a false p).2⁻¹) := by
  refine Prod.ext ?_ ?_
  · exact congrArg Prod.snd (model_coordMap e a (c := false) h).symm
  · change atInfinity p.direction = (affine p.direction)⁻¹
    rw [← atInfinity_coe,← affine_symm,affine.left_inv h.2]

end PointBlowup

end ComplexGeometry
