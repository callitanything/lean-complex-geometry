module

import ComplexGeometry.Sheaf.Comparison.Real.CechRefinement
public import ComplexGeometry.Sheaf.Comparison.Real.CechScalar
import ComplexGeometry.Sheaf.Cohomology.DegreeOne.FirstCechRepresentative

/-!
# Representing a pair on the same point-indexed cover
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
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

theorem exists_holomorphicCech_pair (x y : holomorphicCohomology E X 1) :
    ∃ (U : X → Opens X) (hu : iSup U = ⊤)
      (z w : A (holomorphicAdditiveSheaf E X) U 1)
      (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
      (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0),
      holomorphicCechClass hu hz = x ∧ holomorphicCechClass hu hw = y := by
  let F := holomorphicAdditiveSheaf E X
  obtain ⟨U,hU,hu,z,hz,he⟩ := exists_centered_cech_one F x
  obtain ⟨V,hV,hv,w,hw,hf⟩ := exists_centered_cech_one F y
  let W := fun i ↦ U i ⊓ V i
  have hei : iSup W = ⊤ :=
    top_unique fun i _ ↦ Opens.mem_iSup.mpr ⟨i,hU i,hV i⟩
  let r : Refinement (X := TopCat.of X) U W := ⟨id,fun _ ↦ inf_le_left⟩
  let s : Refinement (X := TopCat.of X) V W := ⟨id,fun _ ↦ inf_le_right⟩
  refine ⟨W,hei,_,_,pull_holomorphicCochain_closed r hz,pull_holomorphicCochain_closed s hw,?_,?_⟩
  · exact (holomorphicCechClass_pull r hu hei hz).trans he
  · exact (holomorphicCechClass_pull s hv hei hw).trans hf

end ComplexGeometry
