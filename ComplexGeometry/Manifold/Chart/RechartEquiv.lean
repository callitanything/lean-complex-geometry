module

public import ComplexGeometry.Manifold.Topology.LocalIndex.ChangeModel

/-!
# Changing the model by a complex linear equivalence
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.SurfaceIndex

open Module

variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] (L : E ≃L[ℂ] F)

/-- The identity map with target coordinates postcomposed by a
continuous complex linear equivalence. -/
def rechartEquiv (X : Type) [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ,E) ∞ X] :
    letI := rechart L X
    X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ X := by
  letI := rechart L X
  letI := rechart_isManifold (X := X) L
  refine ⟨Equiv.refl X,?_,?_⟩
  · intro x
    rw [contMDiffAt_iff_target]
    refine ⟨continuousAt_id,?_⟩
    have he : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E x) x :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) (mem_chart_source E x)
    exact (L.contDiff.contMDiff.contMDiffAt.comp x he)
  · intro x
    rw [contMDiffAt_iff_target]
    refine ⟨continuousAt_id,?_⟩
    have hf : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ (chartAt F x) x :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) (mem_chart_source F x)
    apply (L.symm.contDiff.contMDiff.contMDiffAt.comp x hf).congr_of_eventuallyEq
    exact Eventually.of_forall fun y ↦ (L.symm_apply_apply (chartAt E x y)).symm

end ComplexGeometry.SurfaceIndex
