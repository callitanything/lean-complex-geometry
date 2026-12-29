module

public import ComplexGeometry.Sheaf.Comparison.Real.CechScalar

/-!
# Real linear combinations on a common holomorphic Čech cover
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
  {U : X → Opens X}

theorem holomorphicCechClass_add (hu : iSup U = ⊤) {z w : A (holomorphicAdditiveSheaf E X) U 1}
    (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
    (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0) :
    holomorphicCechClass hu (z := z + w) (by rw [map_add,hz,hw,add_zero]) =
      holomorphicCechClass hu hz + holomorphicCechClass hu hw := by
  unfold holomorphicCechClass
  rw [cl_add z w hz hw,map_add]
  rfl

theorem holomorphicEdge_combination (a b : ℝ) (z w : A (holomorphicAdditiveSheaf E X) U 1)
    {W : Opens X} (i j : X) (hi : W ≤ U i) (hj : W ≤ U j) (v : W) :
    holomorphicEdge (scaleHolomorphicCochain a z + scaleHolomorphicCochain b w) i j hi hj v =
      (a : ℂ) * holomorphicEdge z i j hi hj v + (b : ℂ) * holomorphicEdge w i j hi hj v :=
  rfl

theorem scaleHolomorphicCochain_add_closed (a b : ℝ) {z w : A (holomorphicAdditiveSheaf E X) U 1}
    (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
    (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0) :
    d (holomorphicAdditiveSheaf E X) U 1 (scaleHolomorphicCochain a z + scaleHolomorphicCochain b w) = 0 := by
  rw [map_add,scaleHolomorphicCochain_closed a hz,scaleHolomorphicCochain_closed b hw,add_zero]

theorem holomorphicCechClass_combination (hu : iSup U = ⊤) (a b : ℝ)
    {z w : A (holomorphicAdditiveSheaf E X) U 1}
    (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
    (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0) :
    holomorphicCechClass hu (scaleHolomorphicCochain_add_closed a b hz hw) =
      a • holomorphicCechClass hu hz + b • holomorphicCechClass hu hw := by
  rw [holomorphicCechClass_add hu (scaleHolomorphicCochain_closed a hz)
    (scaleHolomorphicCochain_closed b hw),kappa_scaleHolomorphicCochain,kappa_scaleHolomorphicCochain]

end ComplexGeometry
