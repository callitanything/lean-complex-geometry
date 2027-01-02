module

public import ComplexGeometry.Sheaf.Comparison.Real.CechScalar
public import ComplexGeometry.Sheaf.Comparison.Real.RealPeriodImage
import ComplexGeometry.Sheaf.Comparison.Real.CechRefinement
import ComplexGeometry.Sheaf.Comparison.Real.ImaginaryCoboundary

/-!
# A nonreal class obstructs imaginary primitives on refinements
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

/-- A nonzero real multiple of a class outside the period image admits
no such correction, even after changing the open cover. -/
theorem eq_zero_of_imaginary_primitive_of_nonreal (hu : iSup U = ⊤)
    {w : A (holomorphicAdditiveSheaf E X) U 1} (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0)
    (hn : holomorphicCechClass hu hw ∉ realPeriodImage E X 1)
    (b : ℝ) (V : X → Opens X) (hv : iSup V = ⊤)
    (r : X → X) (hr : ∀ i, V i ≤ U (r i)) (g : ∀ i, HolomorphicFunction E (V i))
    (hg : ∀ (W : Opens X) (i j : X) (hi : W ≤ V i) (hj : W ≤ V j) (v : W),
      ((b : ℂ) * holomorphicEdge w (r i) (r j) (hi.trans (hr i)) (hj.trans (hr j)) v).im =
        (g j ⟨v.val,hj v.property⟩ - g i ⟨v.val,hi v.property⟩).im) : b = 0 := by
  by_contra hb
  apply hn
  have ht : b • holomorphicCechClass hu hw ∈ realPeriodImage E X 1 := by
    let s : Refinement (X := TopCat.of X) U V := ⟨r,hr⟩
    rw [← kappa_scaleHolomorphicCochain b hu hw,
      ← holomorphicCechClass_pull s hu hv (scaleHolomorphicCochain_closed b hw)]
    refine mem_realPeriodImage_of_imaginary_coboundary (E := E) hv
      (pull_holomorphicCochain_closed s (scaleHolomorphicCochain_closed b hw)) g ?_
    intro W i j hi hj v
    rw [holomorphicEdge_pull,holomorphicEdge_scale]
    exact hg W i j hi hj v
  simpa [inv_smul_smul₀ hb] using (realPeriodImage E X 1).smul_mem b⁻¹ ht

end ComplexGeometry
