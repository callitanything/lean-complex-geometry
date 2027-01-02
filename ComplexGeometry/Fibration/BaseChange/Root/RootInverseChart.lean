module

public import ComplexGeometry.Fibration.BaseChange.Root.RootSheetGerm
import ComplexGeometry.LineBundle.Root.Presentation.Projection

/-!
# The power map in the actual lifted charts of the root cover
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)
  [IsManifold 𝓘(ℂ, E) ∞ M]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem chartAt_cover (x : M) (i : D.Sheet x) :
    (chartAt E i.val : D.Cover → E) = chartAt E x ∘ D.projection := by
  simpa only [i.property] using
    (chartAt_liftAtlas E (LineCocycle.Root.isLocalHomeomorph_base
      (s := D.frame) (hn := D.positive) (hs := D.nonzero)) i.val)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem chartAt_cover_center (x : M) (i : D.Sheet x) :
    chartAt E i.val i.val = chartAt E x x := by
  have h := congrFun (D.chartAt_cover x i) i.val
  simpa only [Function.comp_apply, i.property] using h

theorem branchAt_chart (x : M) (i : D.Sheet x) :
    (fun a ↦ (a, D.branchAt x i a)) =ᶠ[𝓝 (chartAt E x x)]
      (fun a ↦ let r := (chartAt E i.val).symm a
               (chartAt E x (D.projection r), D.parameter r)) := by
  let c := chartAt E i.val
  let b := chartAt E x
  let h := D.isLocalDiffeomorph_projection i.val
  have hc : i.val ∈ c.source := mem_chart_source E i.val
  have hct : c i.val ∈ c.target := c.map_source hc
  have hcenter : c i.val = b x := D.chartAt_cover_center x i
  have ht : Tendsto c.symm (𝓝 (b x)) (𝓝 i.val) := by
    rw [← hcenter]
    simpa only [c.left_inv hc] using (c.continuousAt_symm hct).tendsto
  have hbase : ∀ᶠ r in 𝓝 i.val, D.projection r ∈ b.source := by
    apply h.contMDiffAt.continuousAt.preimage_mem_nhds
    simpa only [i.property] using b.open_source.mem_nhds (mem_chart_source E x)
  have hright : ∀ᶠ a in 𝓝 (b x), a ∈ c.target := by
    rw [← hcenter]
    exact c.open_target.mem_nhds hct
  filter_upwards [hright, ht.eventually hbase, ht.eventually h.localInverse_eventuallyEq_left] with a ha hb hleft
  have hchart : b (D.projection (c.symm a)) = a := by
    have hh := c.right_inv ha
    rw [D.chartAt_cover x i] at hh
    exact hh
  have heq : b.symm a = D.projection (c.symm a) := by
    calc
      b.symm a = b.symm (b (D.projection (c.symm a))) := congrArg b.symm hchart.symm
      _ = _ := b.left_inv hb
  change (a, D.parameter (h.localInverse (b.symm a))) =
    (b (D.projection (c.symm a)), D.parameter (c.symm a))
  change h.localInverse (D.projection (c.symm a)) = c.symm a at hleft
  rw [heq, hleft, hchart]

end RootPresentation

end ComplexGeometry
