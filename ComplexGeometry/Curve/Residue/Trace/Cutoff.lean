module

public import ComplexGeometry.Curve.Residue.Trace.Disc
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.BaseForm

/-!
# Cutoffs in a coordinate disc

A smooth function in the coordinate of a chart with support in a disc extends by zero
to a smooth function on the curve.
-/

@[expose] public noncomputable section

open TopologicalSpace IsManifold CategoryTheory Opposite Set Filter Metric
open scoped ContDiff Manifold Topology
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation
open ComplexGeometry ComplexGeometry.ANNSComparison

namespace ComplexGeometry.ResidueTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
variable (e : ℂ ≃L[ℂ] (Fin 1 → ℂ))

open scoped Classical in
/-- The function `χ` of the coordinate at `p`, and zero outside the chart. -/
def chartCutoff (p : M) (χ : ℂ → ℝ) (x : M) : ℂ :=
  if x ∈ (chartAt ℂ p).source then (χ (chartAt ℂ p x) : ℂ) else 0

omit [IsManifold 𝓘(ℂ) ∞ M] in
theorem chartCutoff_of_mem {p : M} (χ : ℂ → ℝ) {x : M} (hx : x ∈ (chartAt ℂ p).source) :
    chartCutoff p χ x = χ (chartAt ℂ p x) := ite_eq_left hx

variable [T2Space M] {p : M} {χ : ℂ → ℝ} {R s : ℝ}

omit [IsManifold 𝓘(ℂ) ∞ M] in
/-- The function vanishes near the points outside the disc. -/
theorem chartCutoff_eventually_zero (hR : closedBall (chartAt ℂ p p) R ⊆ (chartAt ℂ p).target)
    (hs : s < R) (h₀ : ∀ z, z ∉ closedBall (chartAt ℂ p p) s → χ z = 0) {x : M} (hx : x ∉ coordinateDisc p R) :
    ∀ᶠ y in 𝓝 x, chartCutoff p χ y = 0 := by
  let z := chartAt ℂ p
  have hsub : closedBall (z p) s ⊆ z.target := (closedBall_subset_closedBall hs.le).trans hR
  have hK : IsCompact (z.symm '' closedBall (z p) s) :=
    (isCompact_closedBall _ _).image_of_continuousOn (z.continuousOn_symm.mono hsub)
  have hxK : x ∉ z.symm '' closedBall (z p) s := by
    rintro ⟨w,hw,rfl⟩
    refine hx ⟨z.map_target (hsub hw),?_⟩
    change z (z.symm w) ∈ ball (z p) R
    rw [z.right_inv (hsub hw)]
    exact closedBall_subset_ball hs hw
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
  by_cases hyz : y ∈ z.source
  · rw [chartCutoff_of_mem χ hyz,h₀ _ fun h ↦ hy ⟨z y,h,z.left_inv hyz⟩,Complex.ofReal_zero]
  · exact ite_eq_right hyz

theorem smoothOn_chartCutoff (hR : closedBall (chartAt ℂ p p) R ⊆ (chartAt ℂ p).target)
    (hs : s < R) (h₀ : ∀ z, z ∉ closedBall (chartAt ℂ p p) s → χ z = 0) (hχ : ContDiff ℝ ∞ χ) :
    (ScalarForm.trivialLine (coordinateAtlas ℂ M e)).SmoothOn ⊤ (chartCutoff p χ) := by
  intro a w hw
  refine ContDiffAt.contDiffWithinAt ?_
  have hc : Tendsto a.val.e.symm (𝓝 w) (𝓝 (a.val.e.symm w)) := a.val.e.continuousAt_symm hw.1
  by_cases hx : a.val.e.symm w ∈ coordinateDisc p R
  · have hg : (coordinateAtlas ℂ M e).Good (chartAt ℂ p) (a.val.e.symm w) :=
      (good_iff ℂ M e _ _).mpr (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hx.1)
    have ha : ContDiffAt ℝ ∞ (chartAt ℂ p ∘ a.val.e.symm) w :=
      (a.val.analytic hw hg).contDiffAt.restrict_scalars ℝ
    have h : ContDiffAt ℝ ∞ (fun v ↦ (χ (chartAt ℂ p (a.val.e.symm v)) : ℂ)) w :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp w (hχ.contDiffAt.comp w ha)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually ((chartAt ℂ p).open_source.mem_nhds hx.1)] with v hv
    exact chartCutoff_of_mem χ hv
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    exact hc.eventually (chartCutoff_eventually_zero hR hs h₀ hx)

end ComplexGeometry.ResidueTrace
