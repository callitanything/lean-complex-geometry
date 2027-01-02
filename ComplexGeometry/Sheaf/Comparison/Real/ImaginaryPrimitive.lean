module

public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology

/-!
# Imaginary parts of a pair of holomorphic Čech cochains
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U : X → Opens X}

/-- Evaluate an entry of a holomorphic Čech one-cochain on any open
set contained in the two indicated open sets. -/
abbrev holomorphicEdge {ι : Type} {D : ι → Opens X}
    (z : A (holomorphicAdditiveSheaf E X) D 1) {W : Opens X}
    (i j : ι) (hi : W ≤ D i) (hj : W ≤ D j) : HolomorphicFunction E W :=
  edge (holomorphicAdditiveSheaf E X).obj D z i j hi hj

/-- Some nontrivial real combination has imaginary part equal to
the imaginary part of a holomorphic coboundary on a refinement.
Neither cover is required to be centered. -/
def HasImaginaryPrimitiveCombination (z w : A (holomorphicAdditiveSheaf E X) U 1) : Prop :=
  ∃ (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧
    ∃ (V : X → Opens X) (_ : iSup V = ⊤) (r : X → X) (hr : ∀ i, V i ≤ U (r i))
      (g : ∀ i, HolomorphicFunction E (V i)),
    ∀ (W : Opens X) (i j : X) (hi : W ≤ V i) (hj : W ≤ V j) (v : W),
      ((a : ℂ) * holomorphicEdge z (r i) (r j) (hi.trans (hr i)) (hj.trans (hr j)) v +
       (b : ℂ) * holomorphicEdge w (r i) (r j) (hi.trans (hr i)) (hj.trans (hr j)) v).im =
        (g j ⟨v.val,hj v.property⟩ - g i ⟨v.val,hi v.property⟩).im

end ComplexGeometry
