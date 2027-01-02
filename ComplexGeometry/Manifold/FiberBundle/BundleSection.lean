module

import ComplexGeometry.Manifold.FiberBundle.BundleChart
public import ComplexGeometry.Manifold.FiberBundle.Basic

/-!
# Local sections through prescribed points of a holomorphic fiber bundle

Together with properness, these properties allow the direct image
criterion over a curve to be used without any critical value analysis.
-/

public section

open Function Set Filter
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.IsHolomorphicFiberBundle

variable {E D W F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace F] [ChartedSpace W F]
  {Y B : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
  [TopologicalSpace B] [ChartedSpace D B]
  {f : Y → B} (h : IsHolomorphicFiberBundle E D W F f)

include h

theorem exists_local_section_through (y : Y) :
    ∃ s : B → Y, s (f y) = y ∧ ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ, E) ∞ s (f y) ∧
      ∀ᶠ b in 𝓝 (f y), f (s b) = b := by
  obtain ⟨U, hb, ⟨t⟩⟩ := h.exists_chart (f y)
  let w := (t.chart y).2
  let s : B → Y := fun b ↦ t.coord b w
  have hy : y ∈ t.chart.source := t.mem_source hb
  refine ⟨s, ?_, ?_, ?_⟩
  · change t.chart.symm (f y, (t.chart y).2) = y
    rw [← t.fst y hy, Prod.mk.eta]
    exact t.chart.left_inv hy
  · have hi : ContMDiff 𝓘(ℂ, D) (𝓘(ℂ, D).prod 𝓘(ℂ, W)) ∞
        (fun b : B ↦ (b, w)) := contMDiff_id.prodMk contMDiff_const
    have ht : ContMDiffAt (𝓘(ℂ, D).prod 𝓘(ℂ, W)) 𝓘(ℂ, E) ∞
        t.chart.symm (f y, w) := t.chart.contMDiffOn_invFun.contMDiffAt
          (t.chart.open_target.mem_nhds (t.mem_target hb w))
    exact ht.comp (f y) (hi (f y))
  · filter_upwards [t.isOpen.mem_nhds hb] with b hb'
    exact t.coord_proj hb' w

theorem isOpenMap : IsOpenMap f := by
  intro V hV
  apply isOpen_iff_mem_nhds.mpr
  rintro b ⟨y, hy, rfl⟩
  obtain ⟨s, hs, hcont, hright⟩ := h.exists_local_section_through y
  have hsV : ∀ᶠ z in 𝓝 (f y), s z ∈ V := by
    apply hcont.continuousAt.eventually
    rw [hs]
    exact hV.mem_nhds hy
  filter_upwards [hsV, hright] with z hz he
  exact ⟨s z, hz, he⟩

theorem isPreconnected_fiber [PreconnectedSpace F] (b : B) :
    IsPreconnected (f ⁻¹' {b}) := by
  obtain ⟨U, hb, ⟨t⟩⟩ := h.exists_chart b
  have hc := t.coordinate hb
  have he : range (t.coord b) = f ⁻¹' {b} := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact hc.2.1 w
    · intro hy
      exact hc.exists_preimage hy
  rw [← he]
  exact isPreconnected_range hc.1.continuous

end ComplexGeometry.IsHolomorphicFiberBundle
