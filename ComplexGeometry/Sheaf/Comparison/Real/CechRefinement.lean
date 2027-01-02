module

public import ComplexGeometry.Sheaf.Comparison.Real.CechScalar
import ANNS.ChapterII.CechRefinementDescent

/-!
# Holomorphic Čech classes and their values on refinements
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
  {V : X → Opens X}

theorem holomorphicEdge_pull (r : Refinement (X := TopCat.of X) U V)
    (z : A (holomorphicAdditiveSheaf E X) U 1) {W : Opens X}
    (i j : X) (hi : W ≤ V i) (hj : W ≤ V j) (v : W) :
    holomorphicEdge (pull (holomorphicAdditiveSheaf E X).obj r 1 z) i j hi hj v =
      holomorphicEdge z (r.index i) (r.index j) (hi.trans (r.le i)) (hj.trans (r.le j)) v :=
  congrArg (fun q : HolomorphicFunction E W ↦ q v)
    (edge_pull (holomorphicAdditiveSheaf E X).obj r z i j hi hj)

theorem pull_holomorphicCochain_closed (r : Refinement (X := TopCat.of X) U V)
    {z : A (holomorphicAdditiveSheaf E X) U 1}
    (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0) :
    d (holomorphicAdditiveSheaf E X) V 1 (pull (holomorphicAdditiveSheaf E X).obj r 1 z) = 0 := by
  rw [d_pull r z,hz,map_zero]

theorem holomorphicCechClass_pull (r : Refinement (X := TopCat.of X) U V)
    (hu : iSup U = ⊤) (hv : iSup V = ⊤) {z : A (holomorphicAdditiveSheaf E X) U 1}
    (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0) :
    holomorphicCechClass hv (pull_holomorphicCochain_closed r hz) =
      holomorphicCechClass hu hz := by
  unfold holomorphicCechClass
  rw [← cl_pull r z hz,kappa_refine]

end ComplexGeometry
