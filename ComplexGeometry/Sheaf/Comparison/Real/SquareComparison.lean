module

public import ANNS.ChapterII.TransitionEdges
public import ComplexGeometry.Sheaf.Comparison.Real.CechScalar
public import ComplexGeometry.Sheaf.Comparison.Real.RealPeriodImage
import ComplexGeometry.Sheaf.Comparison.Real.CechRefinement
import ComplexGeometry.Sheaf.Comparison.Real.ImaginaryCoboundary
import ComplexGeometry.Sheaf.Comparison.Real.ImaginaryLift
import ComplexGeometry.Sheaf.Comparison.Real.RealCochain

/-!
# Real corrections when the first cochain need not be closed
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

/-- The coefficient of the first cochain must be nonzero. After a
holomorphic correction the combination takes locally constant real
values on the refining intersections. -/
theorem HasImaginaryPrimitiveCombination.exists_real_correction
    (hu : iSup U = ⊤)
    {w : A (holomorphicAdditiveSheaf E X) U 1} (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0)
    (hn : holomorphicCechClass hu hw ∉ realPeriodImage E X 1)
    {z : A (holomorphicAdditiveSheaf E X) U 1} (h : HasImaginaryPrimitiveCombination z w) :
    ∃ (a : ℝ) (_ : a ≠ 0) (b : ℝ)
      (V : X → Opens X) (_ : iSup V = ⊤) (r : X → X) (hr : ∀ i, V i ≤ U (r i))
      (g : ∀ i, HolomorphicFunction E (V i)) (c : A (GX (TopCat.of X) ℝ) V 1),
    ∀ (W : Opens X) (i j : X) (hi : W ≤ V i) (hj : W ≤ V j) (v : W),
      (Transition.value (X := TopCat.of X) (G := ℝ) c i j v : ℂ) =
        (a : ℂ) * holomorphicEdge z (r i) (r j) (hi.trans (hr i)) (hj.trans (hr j)) v +
        (b : ℂ) * holomorphicEdge w (r i) (r j) (hi.trans (hr i)) (hj.trans (hr j)) v -
        (g j ⟨v.val,hj v.property⟩ - g i ⟨v.val,hi v.property⟩) := by
  obtain ⟨a,b,hab,V,hv,r,hr,g,hg⟩ := h
  have ha : a ≠ 0 := by
    intro ha
    apply hab.resolve_left (not_not.mpr ha)
    apply eq_zero_of_imaginary_primitive_of_nonreal hu hw hn b V hv r hr g
    intro W i j hi hj v
    simpa [ha] using hg W i j hi hj v
  let F := holomorphicAdditiveSheaf E X
  let s : Refinement (X := TopCat.of X) U V := ⟨r,hr⟩
  let t : A F V 1 := pull F.obj s 1 (scaleHolomorphicCochain a z + scaleHolomorphicCochain b w)
  obtain ⟨u,hu'⟩ := exists_holomorphic_boundary_with_edges g
  have he : ∀ (W : Opens X) (i j : X) (hi : W ≤ V i) (hj : W ≤ V j) (v : W),
      (holomorphicEdge (E := E) (t - d F V 0 u) i j hi hj v).im = 0 := by
    intro W i j hi hj v
    change (holomorphicEdge (E := E) t i j hi hj v -
      holomorphicEdge (E := E) (d F V 0 u) i j hi hj v).im = 0
    rw [Complex.sub_im,hu' W i j hi hj v]
    exact sub_eq_zero.mpr ((congrArg Complex.im (holomorphicEdge_pull s _ i j hi hj v)).trans
      (hg W i j hi hj v))
  obtain ⟨c,hc⟩ := exists_real_cochain_of_im_eq_zero (E := E) _ he
  refine ⟨a,ha,b,V,hv,r,hr,g,c,fun W i j hi hj v ↦ ?_⟩
  rw [Transition.value_edge (X := TopCat.of X) c i j hi hj v]
  have eq := congrArg (fun e : A F V 1 ↦ holomorphicEdge (E := E) e i j hi hj v) hc
  refine eq.trans ?_
  change holomorphicEdge (E := E) t i j hi hj v -
    holomorphicEdge (E := E) (d F V 0 u) i j hi hj v = _
  rw [hu' W i j hi hj v]
  exact congrArg (· - _) (holomorphicEdge_pull s _ i j hi hj v)

end ComplexGeometry
