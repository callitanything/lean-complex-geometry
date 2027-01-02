module

import ComplexGeometry.Sheaf.Comparison.Real.RealCochain
public import ComplexGeometry.Sheaf.Comparison.Real.RealPeriodImage
public import ComplexGeometry.Sheaf.Comparison.Real.ImaginaryPrimitive

/-!
# The class of a holomorphic cocycle with real values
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

set_option backward.isDefEq.respectTransparency false in
theorem mem_realPeriodImage_of_im_eq_zero (hu : iSup U = ⊤)
    {z : A (holomorphicAdditiveSheaf E X) U 1} (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
    (hz' : ∀ (W : Opens X) (i j : X) (hi : W ≤ U i) (hj : W ≤ U j) (v : W),
      (holomorphicEdge z i j hi hj v).im = 0) :
    kappa (holomorphicAdditiveSheaf E X) 1 hu (cl z hz) ∈ realPeriodImage E X 1 := by
  obtain ⟨v,hv⟩ := exists_real_cochain_of_im_eq_zero z hz'
  subst z
  have hd : d (GX (TopCat.of X) ℝ) U 1 v = 0 := by
    apply injective_real_holomorphic_cochain (E := E) U 2
    rw [← d_cm,hz,map_zero]
  refine ⟨kappa (GX (TopCat.of X) ℝ) 1 hu (cl v hd),?_⟩
  rw [← cl_cm,kappa_natural]
  rfl

end ComplexGeometry
