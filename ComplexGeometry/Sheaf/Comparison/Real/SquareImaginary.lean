module

public import ComplexGeometry.Sheaf.Comparison.Real.ImaginaryPrimitive

/-!
# Imaginary differences from squared absolute values of holomorphic functions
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

/-- Holomorphic local functions with locally constant jumps, whose half
squared norms produce the imaginary part of the cochain. Only the
imaginary part is required to be a coboundary here. -/
def HasSquareImaginaryDifference (z : A (holomorphicAdditiveSheaf E X) U 1) : Prop :=
  ∃ G : ∀ i, HolomorphicFunction E (U i),
    ∀ (W : Opens X) (i j : X) (hi : W ≤ U i) (hj : W ≤ U j),
      IsLocallyConstant (fun v : W ↦
        G j ⟨v.val,hj v.property⟩ - G i ⟨v.val,hi v.property⟩) ∧
      ∀ v : W, (holomorphicEdge z i j hi hj v).im =
        ‖G j ⟨v.val,hj v.property⟩‖ ^ 2 / 2 - ‖G i ⟨v.val,hi v.property⟩‖ ^ 2 / 2

variable (E X) in
/-- Compare a cochain of this special form with a closed holomorphic
cocycle. The first cochain need not itself be closed. -/
def HasSquareImaginaryComparison : Prop :=
  ∀ U : X → Opens X, iSup U = ⊤ →
    ∀ z w : A (holomorphicAdditiveSheaf E X) U 1,
      HasSquareImaginaryDifference z →
      d (holomorphicAdditiveSheaf E X) U 1 w = 0 → HasImaginaryPrimitiveCombination z w

end ComplexGeometry
