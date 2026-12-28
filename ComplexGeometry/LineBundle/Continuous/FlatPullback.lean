module

public import ComplexGeometry.LineBundle.Continuous.FlatFrame

/-!
# Pullback of continuous changes of frame and flat presentations
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace ANNS.CousinData
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

theorem gaugeRelated_pullback {X Y G ι κ : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Group G] [TopologicalSpace G]
    {c : Cocycle ι X G} {d : Cocycle κ X G} (h : GaugeRelated c d) (f : C(Y,X)) :
    GaugeRelated (c.pullback f) (d.pullback f) := by
  obtain ⟨D,he⟩ := h
  let B : Change (c.pullback f) (d.pullback f) X :=
    { W := fun i ↦ f ⁻¹' D.W i
      opened := fun i ↦ (D.opened i).preimage f.continuous
      cover := fun y ↦ D.cover (f y)
      l := D.l
      r := D.r
      left := fun i _ hy ↦ D.left i hy
      right := fun i _ hy ↦ D.right i hy
      ψ := fun i ↦ D.ψ i ∘ f
      cont := fun i ↦ (D.cont i).comp f.continuous.continuousOn (fun _ hy ↦ hy) }
  exact gauge_of_change B fun i j y hy hy' ↦ he i j (f y) hy hy'

namespace LineCocycle

variable {E F ι : Type*} {M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
  {f : N → M} (hf : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ f)

theorem AdmitsFlatPresentation.pullback (h : L.AdmitsFlatPresentation) :
    (L.pullback hf).AdmitsFlatPresentation := by
  obtain ⟨J,c,hc,he⟩ := h
  let g : C(N,M) := ⟨f,hf.continuous⟩
  exact ⟨J,c.pullback g,c.pullback_isFlat g hc,gaugeRelated_pullback he g⟩

theorem AdmitsFlatPresentation.isContinuouslyTrivial_pullback [SimplyConnectedSpace N]
    (h : L.AdmitsFlatPresentation) : (L.pullback hf).IsContinuouslyTrivial :=
  (h.pullback hf).isContinuouslyTrivial

end LineCocycle

end ComplexGeometry
