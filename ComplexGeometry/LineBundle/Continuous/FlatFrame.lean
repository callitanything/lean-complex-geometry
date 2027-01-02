module

import ComplexGeometry.LineBundle.Continuous.ContinuousRefinement
public import Mathlib.Topology.Algebra.Group.Units
public import ANNS.ChapterI.FlatSimplyConnectedGauge
public import ComplexGeometry.LineBundle.Continuous.ContinuousFrame

/-!
# Flat continuous presentations on simply connected spaces
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace ANNS.CousinData
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] (L : LineCocycle E M ι) (K : LineCocycle E M κ)

/-- The transition functions can be made locally constant by a continuous
change of frames. No holomorphic flatness is asserted. -/
def AdmitsFlatPresentation : Prop :=
  ∃ (J : Type) (c : Cocycle J M ℂˣ), c.IsFlat ∧ GaugeRelated L.continuousCocycle c

theorem isContinuouslyTrivial_of_flat_gauge [SimplyConnectedSpace M]
    {c : Cocycle κ M ℂˣ} (hc : c.IsFlat) (h : GaugeRelated L.continuousCocycle c) :
    L.IsContinuouslyTrivial := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  obtain ⟨ψ,hψ,he⟩ := c.flat_trivializing_gauge hc
  let D : Change c (trivial E M).continuousCocycle κ :=
    { W := c.U
      opened := c.isOpen_U
      cover := c.cover
      l := id
      r := fun _ ↦ ()
      left := fun _ ↦ Subset.rfl
      right := fun _ _ _ ↦ Opens.mem_top _
      ψ := ψ
      cont := fun i ↦ continuousOn_iff_continuous_domRestrict.mpr (hψ i).continuous }
  apply L.isContinuouslyTrivial_iff_gauge.mpr
  apply GaugeRelated.symm
  apply h.trans
  apply gauge_of_change D
  intro i j x hi hj
  refine (he i j x hi hj).trans ?_
  apply Units.ext
  exact ((trivial E M).continuousCocycle_val (i := ()) (j := ()) (x := x)
    (Opens.mem_top _) (Opens.mem_top _)).symm

variable {L}

theorem AdmitsFlatPresentation.isContinuouslyTrivial [SimplyConnectedSpace M]
    (h : L.AdmitsFlatPresentation) : L.IsContinuouslyTrivial := by
  obtain ⟨_,_,hc,he⟩ := h
  exact L.isContinuouslyTrivial_of_flat_gauge hc he

end LineCocycle

end ComplexGeometry
