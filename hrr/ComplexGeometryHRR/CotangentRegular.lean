module

public import ComplexGeometryHRR.CotangentPointEquiv

@[expose] public section

/-! The pointwise covector comparison preserves holomorphic regularity. -/
noncomputable section
namespace IndexInterop
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.HolomorphicDeRham
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation ANNS.ChapterIII.ComplexTangent
open TopologicalSpace IsManifold Filter
open scoped ContDiff Manifold Topology
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual dual-bundle regularity is precisely regularity of the
original chart covector. -/
theorem covector_good_iff_regular (α : X → E →L[ℂ] ℂ) (x : X) :
    (Tangent.cotangent (pure E X e)).data.Good (fun y ↦ covectorModelEquiv E e (α y)) x ↔
      RegularAt α x := by
  let b := pure E X e
  let P := (Tangent.bundle b).data
  have hx : x ∈ P.U x := b.mem x
  rw [Dual.good_iff P hx, good_iff_banach E X e]
  have he : (fun y ↦ Dual.express P x y (covectorModelEquiv E e (α y))) =ᶠ[𝓝 x]
      (fun y ↦ (chartCovector α x y).comp e.symm.toContinuousLinearMap) := by
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
    exact covector_express_chart E X e α x y hy
  constructor
  · intro h
    have h' := h.congr_of_eventuallyEq he.symm
    have h'' := h'.clm_comp (contMDiffAt_const : ContMDiffAt 𝓘(ℂ, E) _ ∞
      (fun _ : X ↦ e.toContinuousLinearMap) x)
    apply h''.congr_of_eventuallyEq
    filter_upwards with y
    ext v
    simp [chartCovector]
  · intro h
    have h' := h.clm_comp (contMDiffAt_const : ContMDiffAt 𝓘(ℂ, E) _ ∞
      (fun _ : X ↦ e.symm.toContinuousLinearMap) x)
    exact h'.congr_of_eventuallyEq he

end IndexInterop
