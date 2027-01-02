module

public import ComplexGeometry.Manifold.Chart.ChartDifferential
import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube

/-!
# The preferred tangent coordinates on an open subset
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B]

theorem modelDifferential_openVal (U : Opens M) (x : U) :
    modelDifferential E E (Subtype.val : U → M) x = LinearMap.id := by
  have hd := ((contMDiff_subtypeVal (I := 𝓘(ℂ,E)) (U := U) (n := ∞) x).mdifferentiableAt
    (by simp)).hasMFDerivAt.2
  rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at hd
  have hh : HasFDerivAt (chartAt E x.val ∘ Subtype.val ∘ (chartAt E x).symm)
      (show E →L[ℂ] E from mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (Subtype.val : U → M) x)
      (chartAt E x x) := hd
  have he : (chartAt E x.val ∘ Subtype.val ∘ (chartAt E x).symm) =ᶠ[𝓝 (chartAt E x x)] id := by
    filter_upwards [(chartAt E x).open_target.mem_nhds
      ((chartAt E x).map_source (mem_chart_source E x))] with z hz
    exact (chartAt E x).right_inv hz
  exact congrArg ContinuousLinearMap.toLinearMap
    (hh.unique ((hasFDerivAt_id (𝕜 := ℂ) _).congr_of_eventuallyEq he))

theorem modelDifferential_tubeProjection {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    (U : Opens B) (x : fiberTube hp.continuous U) :
    modelDifferential E F (tubeProjection hp.continuous U) x =
      modelDifferential E F p x.val := by
  have he : (modelDifferential F F (Subtype.val : U → B) (tubeProjection hp.continuous U x)).comp
      (modelDifferential E F (tubeProjection hp.continuous U) x) =
      (modelDifferential E F p x.val).comp (modelDifferential E E
        (Subtype.val : fiberTube hp.continuous U → M) x) := by
    have h₁ := mfderiv_comp x
      ((contMDiff_subtypeVal (I := 𝓘(ℂ,F)) (U := U) (n := ∞) _).mdifferentiableAt (by simp))
      ((contMDiff_tubeProjection hp U x).mdifferentiableAt (by simp))
    have h₂ := mfderiv_comp x ((hp x.val).mdifferentiableAt (by simp))
      ((contMDiff_subtypeVal (I := 𝓘(ℂ,E)) (U := fiberTube hp.continuous U)
        (n := ∞) x).mdifferentiableAt (by simp))
    exact congrArg ContinuousLinearMap.toLinearMap (h₁.symm.trans h₂)
  rw [modelDifferential_openVal, modelDifferential_openVal] at he
  exact he

end ComplexGeometry
