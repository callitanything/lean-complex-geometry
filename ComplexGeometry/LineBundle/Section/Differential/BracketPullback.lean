module

public import ComplexGeometry.LineBundle.Section.Differential.Bracket
public import ComplexGeometry.LineBundle.Pullback.Basic

/-!
# Pulling back the alternating differential of two sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι}

variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] {i : Y → X}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (s t : L.sections)

theorem sectionBracket_pullback (y : Y) :
    sectionBracket (L.pullbackSections hi s) (L.pullbackSections hi t) y =
      (sectionBracket s t (i y)).comp (modelDifferential F E i y) := by
  let j := L.indexAt (i y)
  have hd (v : L.sections) :
      modelDifferential F ℂ ((L.pullback hi).coeff (L.pullbackSections hi v).val j) y =
        (modelDifferential E ℂ (L.coeff v.val j) (i y)).comp
          (modelDifferential F E i y) := by
    have h := L.mem_sections_iff_at_index.mp v.property (i y)
    exact congrArg ContinuousLinearMap.toLinearMap
      (mfderiv_comp y (h.mdifferentiableAt (by simp)) ((hi y).mdifferentiableAt (by simp)))
  unfold sectionBracket
  rw [show (L.pullback hi).indexAt y = j from rfl,hd,hd]
  rfl

end ComplexGeometry.LineCocycle
