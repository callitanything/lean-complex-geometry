module

import ComplexGeometry.Surface.Fibration.VerticalField.FrameCoordinates
import ComplexGeometry.Surface.Fibration.VerticalField.SurfaceZeroChart
public import ComplexGeometry.Surface.Intersection.Equation.WedgeForm
public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVector
public import ComplexGeometry.Manifold.Topology.LocalIndex.SurfaceZero
import ComplexGeometry.Algebra.AlternatingForm.WedgeReconstruction

/-!
# The local index of a multiple of the field dual to the pencil differential
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable [FiniteDimensional ℂ E] {x : M} {z w : M → ℂ}
variable {V : ∀ y : M, TangentSpace 𝓘(ℂ,E) y} {m : ℕ}
variable {k : Basis (Fin 2) ℂ E} {f : M → ℂ}

theorem HasWedgeForm.surfaceZero (h : HasWedgeForm k f x m) (e : E ≃ₗ[ℂ] ℂ × ℂ)
    {d : M → ℂ} (hd : ContinuousAt d x) (hd₀ : d x ≠ 0)
    (hv : (fun y ↦ modelDifferential E E (chartAt E x) y (V y)) =ᶠ[𝓝 x]
      fun y ↦ d y • surfaceVector e (chartDifferential E ℂ f x y)) :
    SurfaceZero V x m := by
  obtain ⟨_,z,w,g,A,B,C,hq,hz,hw,hg,hg₀,hm,hA,hB,hC,hB₀,hC₀,hj⟩ := h
  have hz' : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ z x :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).contMDiff.contMDiffAt.comp _ hq.contMDiffAt
  have hw' : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ w x :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).contMDiff.contMDiffAt.comp _ hq.contMDiffAt
  let J := chartWedge k z w x
  have hJ : ContinuousAt J x := (contMDiffAt_chartWedge k hz' hw').continuousAt
  have hn : J x ≠ 0 := chartWedge_ne_of_local_pair k hq
  let D (y : M) := d y * (J y)⁻¹
  have hD : ContinuousAt D x := hd.mul (hJ.inv₀ hn)
  refine SurfaceZero.of_coordinate_pair hq hz hw hg hg₀ hm
    (continuousAt_surfaceVectorFrame e hz' hw' hA hB hC hD)
    (bijective_surfaceVectorFrame _ _ _ _ _ _ _ k hn hB₀ hC₀
      (mul_ne_zero hd₀ (inv_ne_zero hn))) ?_
  filter_upwards [hv,hj,hJ.eventually_ne hn] with y hy hy' hy₀
  exact hy.trans (surfaceVector_reconstruction k e _ _ _ hy₀ hy'.1 hy'.2)

end ComplexGeometry
