module

import ComplexGeometry.Sheaf.Comparison.Real.ImaginaryCoboundary
import ComplexGeometry.Sheaf.Comparison.Real.CechCombination
import ComplexGeometry.Sheaf.Comparison.Real.CechRefinement
public import ComplexGeometry.Sheaf.Comparison.Real.CechScalar
public import ComplexGeometry.Sheaf.Comparison.Real.RealPeriodImage

/-!
# A real combination from a comparison of imaginary parts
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

/-- The holomorphic correction may be given on a different cover. -/
theorem HasImaginaryPrimitiveCombination.exists_mem_realPeriodImage
    (hu : iSup U = ⊤) {z w : A (holomorphicAdditiveSheaf E X) U 1}
    (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
    (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0)
    (h : HasImaginaryPrimitiveCombination z w) :
    ∃ (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧
      a • holomorphicCechClass hu hz + b • holomorphicCechClass hu hw ∈ realPeriodImage E X 1 := by
  obtain ⟨a,b,hab,V,hv,r,hr,g,hg⟩ := h
  let s : Refinement (X := TopCat.of X) U V := ⟨r,hr⟩
  have ht := scaleHolomorphicCochain_add_closed a b hz hw
  refine ⟨a,b,hab,?_⟩
  rw [← holomorphicCechClass_combination hu a b hz hw,
    ← holomorphicCechClass_pull s hu hv ht]
  refine mem_realPeriodImage_of_imaginary_coboundary (E := E) hv
    (pull_holomorphicCochain_closed s ht) g ?_
  intro W i j hi hj v
  rw [holomorphicEdge_pull,holomorphicEdge_combination]
  exact hg W i j hi hj v

end ComplexGeometry
