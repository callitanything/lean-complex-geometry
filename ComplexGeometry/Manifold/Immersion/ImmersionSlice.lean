module

public import Mathlib.Geometry.Manifold.Immersion
public import ComplexGeometry.Manifold.Derivative.LocalInverse

/-!
# Slices in holomorphic coordinates

The embedding condition excludes other sheets of an immersion from
a neighbourhood of the chosen image point.
-/

@[expose] public noncomputable section

open Function Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

/-- A neighbourhood of a point where a set is the horizontal slice. -/
def IsHolomorphicSliceAt (F D E : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (S : Set M) (x : M) : Prop :=
  ∃ c : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F × D) M (F × D) ∞, x ∈ c.source ∧
    ∀ᶠ y in 𝓝 x, y ∈ S ↔ (c y).2 = 0

variable {F D E X M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [TopologicalSpace X] [ChartedSpace F X]
  [TopologicalSpace M] [ChartedSpace E M] {i : X → M} {a : X}

variable (h : IsImmersionAtOfComplement D 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i a)

private def immersionSliceChart :
    PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F × D) M (F × D) ∞ := by
  let c : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) M E ∞ :=
    { toPartialEquiv := h.codChart.toPartialEquiv
      open_source := h.codChart.open_source
      open_target := h.codChart.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas }
  let p : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F × D) E (F × D) ∞ :=
    { toPartialEquiv := h.equiv.symm.toEquiv.toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := h.equiv.symm.contDiff.contMDiff.contMDiffOn
      contMDiffOn_invFun := h.equiv.contDiff.contMDiff.contMDiffOn }
  exact c.trans p

private theorem immersionSliceChart_apply {b : X} (hb : b ∈ h.domChart.source) :
    immersionSliceChart h (i b) = (h.domChart b, 0) := by
  change h.equiv.symm (h.codChart (i b)) = _
  apply h.equiv.symm_apply_eq.mpr
  have htarget : h.domChart b ∈ (h.domChart.extend 𝓘(ℂ,F)).target := by
    exact (h.domChart.extend 𝓘(ℂ,F)).map_source (by simpa using hb)
  have he := h.writtenInCharts htarget
  change h.codChart (i (h.domChart.symm (h.domChart b))) = h.equiv (h.domChart b,0) at he
  rwa [h.domChart.left_inv hb] at he

include h in
theorem isHolomorphicSliceAt_of_isImmersionAtOfComplement (hi : Topology.IsEmbedding i) :
    IsHolomorphicSliceAt F D E (range i) (i a) := by
  let c := immersionSliceChart h
  have hx : i a ∈ c.source := ⟨h.mem_codChart_source,trivial⟩
  have hs : ∀ᶠ y in 𝓝 (i a), ∀ b, i b = y → b ∈ h.domChart.source := by
    rw [← eventually_comap,← hi.isInducing.nhds_eq_comap]
    exact h.domChart.open_source.mem_nhds h.mem_domChart_source
  have hc := (c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds hx)).continuousAt
  have hfst : (c (i a)).1 ∈ h.domChart.target := by
    rw [show c (i a) = _ from immersionSliceChart_apply h h.mem_domChart_source]
    exact h.domChart.map_source h.mem_domChart_source
  refine ⟨c,hx,?_⟩
  filter_upwards [hs,c.open_source.mem_nhds hx,
    hc.fst.eventually (h.domChart.open_target.mem_nhds hfst)] with y hy hys hyt
  constructor
  · rintro ⟨b,rfl⟩
    rw [show c (i b) = _ from immersionSliceChart_apply h (hy b rfl)]
  · intro hz
    have hb := h.domChart.map_target hyt
    refine ⟨h.domChart.symm (c y).1,?_⟩
    apply c.toOpenPartialHomeomorph.injOn ⟨h.mapsto_domChart_source_codChart_source hb,trivial⟩ hys
    change c (i _) = c y
    rw [show c (i _) = _ from immersionSliceChart_apply h hb,h.domChart.right_inv hyt]
    exact Prod.ext rfl hz.symm

end ComplexGeometry
