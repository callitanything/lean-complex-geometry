module

public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalBox
public import ComplexGeometry.Manifold.Immersion.ImmersionSlice

/-!
# A family of transverse discs inside a prescribed neighborhood
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

theorem IsHolomorphicSliceAt.exists_horizontalBox
    (h : IsHolomorphicSliceAt ℂ ℂ E (p ⁻¹' {b}) x)
    (hp : ContinuousAt p x) (hx : p x = b) {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ H : HorizontalBox E p b x, H.patch ⊆ W := by
  obtain ⟨c,hc,he⟩ := h
  have h0 : (c x).2 = 0 := he.self_of_nhds.mp hx
  have ht : c x ∈ c.target := c.map_source hc
  have hd : ContinuousAt c.symm (c x) :=
    (c.symm.isLocalDiffeomorphAt _ _ _ ht).contMDiffAt.continuousAt
  have hi : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have hl : c.symm (c x) = x := c.left_inv hc
    simpa only [ContinuousAt,hl] using hd
  have hB : ∀ᶠ y in 𝓝 x, p y ∈ (chartAt ℂ b).source :=
    hp.eventually ((chartAt ℂ b).open_source.eventually_mem (hx.symm ▸ mem_chart_source ℂ b))
  have hg : ∀ᶠ a in 𝓝 (c x), a ∈ c.target ∧ c.symm a ∈ W ∧
      p (c.symm a) ∈ (chartAt ℂ b).source ∧ (p (c.symm a) = b ↔ a.2 = 0) := by
    filter_upwards [c.open_target.mem_nhds ht, hi hW, hi.eventually hB,
      hi.eventually he] with a ha hw hb hf
    erw [c.right_inv ha] at hf
    exact ⟨ha,hw,hb,hf⟩
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hg
  exact ⟨⟨c,hc,h0,r,hr,fun _ ha ↦ (hr' ha).1,fun _ ha ↦ (hr' ha).2.2.1,
    fun _ ha ↦ (hr' ha).2.2.2⟩,image_subset_iff.mpr fun _ ha ↦ (hr' ha).2.1⟩

end ComplexGeometry
