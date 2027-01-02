module

public import ComplexGeometry.Fibration.Stein.RankOne.ScalarSlice
public import ComplexGeometry.Topology.Map.Components.FiberComponentSpace
import ComplexGeometry.Topology.Map.Components.RecognizeFiberComponents

/-!
# Identification of the connected components on a saturated open slice
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.FiberComponentSpace.ScalarSlice

open Module Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
variable {p : X → B} (D : ScalarSlice E p) {W : Opens X} (i : W ≤ D.domain)
  {V : Opens ℂ} {q : W → V} (hs : ∀ y z, y ∈ W → p z = p y → z ∈ W)
  (he : ∀ y, (q y).val = D.coord (Set.inclusion i y))

include D i hs he in
theorem project_eq_iff_slice (y z : W) :
    project p y.val = project p z.val ↔ project q y = project q z := by
  have hW : project p ⁻¹' (project p '' (W : Set X)) = (W : Set X) := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro t ⟨s,hsW,heq⟩
    exact hs s t hsW (congrArg (base p) heq.symm)
  constructor
  · intro h
    apply (project_eq_iff q).mpr
    refine (isPreconnected_restricted_project hW z).subset_connectedComponentIn
      (show z ∈ {w : W | project p w.val = project p z.val} from rfl) ?_ h
    intro w hw
    apply Subtype.ext
    rw [he,he]
    exact D.factor _ _ (congrArg (base p) hw)
  · intro h
    let j : W → D.domain := Set.inclusion i
    have hj : Continuous j := continuous_subtypeVal.subtype_mk _
    have hc := (isConnected_fiber_project q (project q z)).isPreconnected
    apply (project_eq_iff p).mpr
    refine (hc.image Subtype.val continuous_subtypeVal.continuousOn).subset_connectedComponentIn
      ⟨z,rfl,rfl⟩ ?_ ⟨y,h,rfl⟩
    rintro _ ⟨w,hw,rfl⟩
    have hz : z ∈ project q ⁻¹' {project q z} := rfl
    refine D.on_level _ (hc.image j hj.continuousOn) _ (mem_image_of_mem j hz)
      _ (mem_image_of_mem j hw) ?_
    rintro _ ⟨t,ht,rfl⟩
    change D.coord (Set.inclusion i t) = D.coord (Set.inclusion i z)
    rw [← he,← he]
    exact congrArg Subtype.val (congrArg (base q) (show project q t = project q z from ht))

end ComplexGeometry.FiberComponentSpace.ScalarSlice
