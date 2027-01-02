module

import ComplexGeometry.Sheaf.Comparison.Real.RealRepresentative
import ComplexGeometry.Sheaf.Comparison.Real.PeriodCriterion
public import ComplexGeometry.Sheaf.Comparison.Real.CechScalar
public import ComplexGeometry.Sheaf.Comparison.Real.RealPeriodImage
import ComplexGeometry.Sheaf.Comparison.Real.CechCombination
import ComplexGeometry.Sheaf.Comparison.Real.CechRefinement

/-!
# Testing a real dependence modulo periods by imaginary primitives
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U : X → Opens X}

theorem hasImaginaryPrimitiveCombination_iff
    (hu : iSup U = ⊤) {z w : A (holomorphicAdditiveSheaf E X) U 1}
    (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
    (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0) :
    HasImaginaryPrimitiveCombination z w ↔
      ∃ (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧
        a • holomorphicCechClass hu hz + b • holomorphicCechClass hu hw ∈ realPeriodImage E X 1 := by
  refine ⟨fun h ↦ h.exists_mem_realPeriodImage hu hz hw,?_⟩
  rintro ⟨a,b,hab,he⟩
  rw [← holomorphicCechClass_combination hu a b hz hw] at he
  obtain ⟨V,hv,r,g,hg⟩ :=
    exists_imaginary_correction_of_mem_realPeriodImage hu
      (scaleHolomorphicCochain_add_closed a b hz hw) he
  refine ⟨a,b,hab,V,hv,r.index,r.le,g,?_⟩
  intro W i j hi hj v
  have h := hg W i j hi hj v
  rwa [holomorphicEdge_pull,holomorphicEdge_combination] at h

end ComplexGeometry
