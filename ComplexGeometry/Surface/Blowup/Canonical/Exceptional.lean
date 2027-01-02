module

import ComplexGeometry.Surface.Blowup.PointBlowupManifold
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.Divisor.Hypersurface.Cartier
public import ComplexGeometry.AnalyticSet.Smooth.SmoothHypersurface
public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas

/-!
# The exceptional divisor as a smooth rational curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
variable [T1Space X] [IsManifold 𝓘(ℂ, E) ∞ X]

omit [T1Space X] [IsManifold 𝓘(ℂ, E) ∞ X] in
theorem isClosedEmbedding_exceptional : Topology.IsClosedEmbedding (exceptional e a) := by
  let : T1Space X := ChartedSpace.t1Space E X
  refine ⟨Topology.IsEmbedding.mk' _ (injective_exceptional e a) (fun q ↦ ?_), ?_⟩
  · apply le_antisymm
    · have h := (PointReplacement.continuousAt_direction
        (p := exceptional e a q) (mem_centeredChart_source e a)).tendsto
      have hc := h.comp (tendsto_comap : Tendsto (exceptional e a)
        (comap (exceptional e a) (𝓝 (exceptional e a q))) (𝓝 (exceptional e a q)))
      have hi : Tendsto id (comap (exceptional e a) (𝓝 (exceptional e a q))) (𝓝 q) := by
        simpa only [Function.comp_def, PointReplacement.direction_exceptional, Function.id_def] using hc
      exact tendsto_id'.mp hi
    · exact ((continuous_exceptional e a).continuousAt (x := q)).tendsto.le_comap
  · rw [range_exceptional]
    exact isClosed_singleton.preimage (continuous_blowdown e a)

theorem injective_mfderiv_exceptional (q : RiemannSphere) :
    Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, E) (exceptional e a) q) := by
  have hr := contMDiffAt_direction_on e a (p := exceptional e a q) (mem_centeredChart_source e a)
  have h := mfderiv_comp q (hr.mdifferentiableAt (by simp))
    ((contMDiff_exceptional e a q).mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℂ) 𝓘(ℂ) id q = _ at h
  rw [mfderiv_id] at h
  intro u v huv
  have he := DFunLike.congr_arg (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) PointReplacement.direction
    (exceptional e a q)) huv
  exact (DFunLike.congr_fun h u).trans (he.trans (DFunLike.congr_fun h v).symm)

theorem isEmbeddedRationalCurve : IsEmbeddedRationalCurve E (exceptional e a) :=
  ⟨contMDiff_exceptional e a,(isClosedEmbedding_exceptional e a).isEmbedding,
    injective_mfderiv_exceptional e a⟩

theorem isSmoothHypersurface : IsSmoothHypersurface ℂ E (range (exceptional e a)) := by
  let := e.symm.toLinearEquiv.finiteDimensional
  exact isSmoothHypersurface_of_closedEmbedding e.toLinearEquiv (contMDiff_exceptional e a)
    (isClosedEmbedding_exceptional e a) (injective_mfderiv_exceptional e a)

omit [T1Space X] [IsManifold 𝓘(ℂ, E) ∞ X] in
private theorem image_lift :
    lift e a '' {a}ᶜ = (range (exceptional e a))ᶜ := by
  rw [range_exceptional]
  ext p
  refine ⟨?_,fun h ↦ ⟨p.base, h, PointReplacement.lift_base h⟩⟩
  rintro ⟨x,hx,rfl⟩
  exact hx

theorem dense_image_lift : Dense (lift e a '' {a}ᶜ) := by
  let := e.symm.toLinearEquiv.finiteDimensional
  rw [image_lift]
  have ht := (isSmoothHypersurface e a).isDefiningSection
  exact ht.dense_ne_zero.mono fun x hx ↦ mt (ht.zero_iff x).mpr hx

end PointBlowup

end ComplexGeometry
