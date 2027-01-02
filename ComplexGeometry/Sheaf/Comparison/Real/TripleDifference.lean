module

import ComplexGeometry.Sheaf.Comparison.Real.SquareComparison
public import ANNS.ChapterII.TransitionEdges
public import ComplexGeometry.Sheaf.Comparison.Real.CechScalar
public import ComplexGeometry.Sheaf.Comparison.Real.RealPeriodImage

/-!
# Real locally constant cochains with a prescribed triple difference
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

private theorem triple_re {a b x y z u v w i j k : ℂ} {r s t : ℝ}
    (h₁ : (r : ℂ) = a * x + b * u - (j - i))
    (h₂ : (s : ℂ) = a * y + b * v - (k - j))
    (h₃ : (t : ℂ) = a * z + b * w - (k - i)) (hw : u + v = w) :
    r + s - t = (a * (x + y - z)).re := by
  have he : ((r + s - t : ℝ) : ℂ) = a * (x + y - z) := by
    rw [Complex.ofReal_sub, Complex.ofReal_add,h₁,h₂,h₃,← hw]
    ring
  rw [← he,Complex.ofReal_re]

/-- Taking the triple difference cancels the auxiliary cocycle and
the holomorphic correction, even when the first cochain is not closed. -/
theorem HasImaginaryPrimitiveCombination.exists_real_triple
    (hu : iSup U = ⊤)
    {w : A (holomorphicAdditiveSheaf E X) U 1} (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0)
    (hn : holomorphicCechClass hu hw ∉ realPeriodImage E X 1)
    {z : A (holomorphicAdditiveSheaf E X) U 1} (h : HasImaginaryPrimitiveCombination z w)
    (D : X → X → X → X → ℝ)
    (hD : ∀ (W : Opens X) (i j k : X) (hi : W ≤ U i) (hj : W ≤ U j)
      (hk : W ≤ U k) (v : W),
      (holomorphicEdge z i j hi hj v + holomorphicEdge z j k hj hk v -
        holomorphicEdge z i k hi hk v).re = D i j k v) :
    ∃ (a : ℝ) (_ : a ≠ 0) (V : X → Opens X) (_ : iSup V = ⊤) (r : X → X)
      (_ : ∀ i, V i ≤ U (r i)) (c : A (GX (TopCat.of X) ℝ) V 1),
      ∀ i j k p, p ∈ V i → p ∈ V j → p ∈ V k →
        Transition.value (X := TopCat.of X) (G := ℝ) c i j p +
        Transition.value (X := TopCat.of X) (G := ℝ) c j k p -
        Transition.value (X := TopCat.of X) (G := ℝ) c i k p = a * D (r i) (r j) (r k) p := by
  obtain ⟨a,ha,b,V,hv,r,hr,g,c,hc⟩ := h.exists_real_correction hu hw hn
  refine ⟨a,ha,V,hv,r,hr,c,fun i j k p hi hj hk ↦ ?_⟩
  let W := V i ⊓ V j ⊓ V k
  have hi' : W ≤ V i := inf_le_left.trans inf_le_left
  have hj' : W ≤ V j := inf_le_left.trans inf_le_right
  have hk' : W ≤ V k := inf_le_right
  let v : W := ⟨p,⟨hi,hj⟩,hk⟩
  have hiu := hi'.trans (hr i)
  have hju := hj'.trans (hr j)
  have hku := hk'.trans (hr k)
  have he := congrArg (fun q : HolomorphicFunction E W ↦ q v)
    (edge_add (holomorphicAdditiveSheaf E X).obj w hw (r i) (r j) (r k) hiu hju hku)
  rw [← hD W (r i) (r j) (r k) hiu hju hku v,← Complex.re_ofReal_mul]
  exact triple_re (hc W i j hi' hj' v) (hc W j k hj' hk' v) (hc W i k hi' hk' v) he

end ComplexGeometry
