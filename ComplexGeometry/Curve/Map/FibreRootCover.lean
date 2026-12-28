module

public import ComplexGeometry.Curve.Map.FibrePowerCharts
public import ComplexGeometry.Analysis.PowerResidue.Basic

/-!
# A common neighbourhood of a fibre with disjoint power charts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

namespace FibrePowerCharts

variable {D B : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
  [TopologicalSpace B] [ChartedSpace ℂ B]
  {q : D → B} {b : B}
variable (A : FibrePowerCharts q b)

/-- The charts account for the entire fibre over `t`, and all the
predicted roots belong to their coordinate domains. -/
structure Covers (t : B) : Prop where
  mem : t ∈ (chartAt ℂ b).source
  cover : ∀ x, q x = t → ∃ i, x ∈ (A.chart i).source
  roots : ∀ i, ∀ z : ℂ, z ^ localMultiplicity q i.val = curveParameter b t →
    z ∈ (A.chart i).target

theorem centre_target (i : ↥(q ⁻¹' {b})) : 0 ∈ (A.chart i).target :=
  A.center i ▸ (A.chart i).map_source (A.mem i)

theorem eventually_covers [IsManifold 𝓘(ℂ) ∞ B] [Finite ↥(q ⁻¹' {b})] (hc : IsClosedMap q) :
    ∀ᶠ t in 𝓝 b, A.Covers t := by
  let U := ⋃ i, (A.chart i).source
  have hu : IsOpen U := isOpen_iUnion fun i ↦ (A.chart i).open_source
  have hb : b ∈ (q '' Uᶜ)ᶜ := by
    rintro ⟨x,hx,hxq⟩
    exact hx (mem_iUnion.mpr ⟨⟨x,hxq⟩, A.mem _⟩)
  have hz : ∀ᶠ t in 𝓝 b, ∀ i, ∀ z : ℂ, z ^ localMultiplicity q i.val = curveParameter b t →
      z ∈ (A.chart i).target := by
    apply eventually_all.mpr
    intro i
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
      ((A.chart i).open_target.mem_nhds (A.centre_target i))
    have ht := (contMDiffAt_curveParameter b).continuousAt.tendsto
    rw [curveParameter_self] at ht
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0
      (pow_pos hr (localMultiplicity q i.val)))] with t h
    exact fun z he ↦ hsub (mem_ball_of_pow_eq (A.pos i) hr (by simpa using h) he)
  filter_upwards [hz, (hc _ hu.isClosed_compl).isOpen_compl.mem_nhds hb,
    (chartAt ℂ b).open_source.mem_nhds (mem_chart_source ℂ b)] with t ht hcov hm
  refine ⟨hm, fun x hx ↦ mem_iUnion.mp ?_, ht⟩
  by_contra hx'
  exact hcov ⟨x,hx',hx⟩

variable {A} {t : B}

theorem Covers.map_root (h : A.Covers t) (i : ↥(q ⁻¹' {b})) {z : ℂ}
    (hz : z ^ localMultiplicity q i.val = curveParameter b t) :
    q ((A.chart i).symm z) = t := by
  have hv := h.roots i z hz
  have hx := (A.chart i).map_target hv
  apply (chartAt ℂ b).injOn (A.base i _ hx) h.mem
  suffices curveParameter b (q ((A.chart i).symm z)) = curveParameter b t from
    sub_left_inj.mp this
  rw [A.power i _ hx, (A.chart i).right_inv hv, hz]

theorem unique_index (i j : ↥(q ⁻¹' {b})) {x : D}
    (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) : i = j :=
  Classical.byContradiction fun hn ↦ disjoint_left.mp (A.separate hn) hi hj

end FibrePowerCharts

end ComplexGeometry
