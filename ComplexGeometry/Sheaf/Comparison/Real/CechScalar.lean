module

public import ComplexGeometry.Sheaf.Comparison.Real.ImaginaryPrimitive

/-!
# Real scalar multiples in holomorphic Čech cohomology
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

/-- The class in the complex vector space of holomorphic cohomology. -/
def holomorphicCechClass (hu : iSup U = ⊤)
    {z : A (holomorphicAdditiveSheaf E X) U 1} (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0) :
    holomorphicCohomology E X 1 :=
  kappa (holomorphicAdditiveSheaf E X) 1 hu (cl z hz)

/-- Real scaling, taken using the unit module over the structure sheaf. -/
def scaleHolomorphicCochain (a : ℝ) (z : A (holomorphicAdditiveSheaf E X) U 1) :
    A (holomorphicAdditiveSheaf E X) U 1 :=
  cm U (additiveSheafMap
    (scalarEnd (SheafOfModules.unit (holomorphicStructureSheaf E X)) (a : ℂ))) 1 z

theorem scaleHolomorphicCochain_closed (a : ℝ)
    {z : A (holomorphicAdditiveSheaf E X) U 1} (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0) :
    d (holomorphicAdditiveSheaf E X) U 1 (scaleHolomorphicCochain a z) = 0 := by
  rw [scaleHolomorphicCochain,d_cm,hz,map_zero]

theorem holomorphicEdge_scale (a : ℝ) (z : A (holomorphicAdditiveSheaf E X) U 1)
    {W : Opens X} (i j : X) (hi : W ≤ U i) (hj : W ≤ U j) (v : W) :
    holomorphicEdge (scaleHolomorphicCochain a z) i j hi hj v =
      (a : ℂ) * holomorphicEdge z i j hi hj v := by
  rfl

theorem kappa_scaleHolomorphicCochain (a : ℝ) (hu : iSup U = ⊤)
    {z : A (holomorphicAdditiveSheaf E X) U 1} (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0) :
    holomorphicCechClass hu (scaleHolomorphicCochain_closed a hz) =
      a • holomorphicCechClass hu hz := by
  unfold holomorphicCechClass scaleHolomorphicCochain
  rw [← cl_cm,kappa_natural]
  rfl

end ComplexGeometry
