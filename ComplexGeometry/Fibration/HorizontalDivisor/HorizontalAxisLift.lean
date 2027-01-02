module

public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalAxis
public import ComplexGeometry.Manifold.Embedding.EmbeddedAtlas
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalTubeDisc
import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalDisc

/-!
# Lifting the marked disc germ to a curve in the tube
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

namespace HorizontalBox

variable (H : HorizontalBox E p b x) (hp : Continuous p) {U : Opens B} (hb : b ∈ U)
  {D : Set (fiberTube hp U)} (A : EmbeddedAtlas ℂ E D)

include hb in
theorem exists_axis_lift (hs : H.discOn hp U (H.chart x).1 ⊆ D) :
    letI := A.chartedSpace
    ∃ c : ℂ → D, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ c 0 ∧
      (fun z ↦ (c z).val.val) =ᶠ[𝓝 0] H.axis := by
  let := A.chartedSpace
  let j := fun y : D ↦ y.val.val
  have hu : H.axis 0 ∈ fiberTube hp U := by
    change p (H.point (H.chart x).1) ∈ U
    rw [H.point_fiber H.center_mem]
    exact hb
  have he : ∀ᶠ z in 𝓝 0, ∃ y, j y = H.axis z := by
    filter_upwards [H.eventually_axis_mem, H.axis_transverse.1.continuousAt.eventually
      ((fiberTube hp U).isOpen.eventually_mem hu)] with z hz hz'
    exact ⟨⟨⟨H.axis z,hz'⟩,hs hz⟩,rfl⟩
  let : Nonempty D := ⟨he.self_of_nhds.choose⟩
  let c := invFun j ∘ H.axis
  have hc : j ∘ c =ᶠ[𝓝 0] H.axis := he.mono fun _ h ↦ invFun_eq h
  refine ⟨c,?_,hc⟩
  apply (A.contMDiffAt_iff (f := c) (y := 0)).mpr
  apply (ContMDiffAt.subtypeVal_comp_iff (fiberTube hp U) _ _).mp
  exact H.axis_transverse.1.congr_of_eventuallyEq hc

end HorizontalBox

end ComplexGeometry
