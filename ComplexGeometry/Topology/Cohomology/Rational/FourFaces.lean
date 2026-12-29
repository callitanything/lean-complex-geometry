module

public import ComplexGeometry.Topology.Cohomology.Rational.CupCocycle

/-!
# Four consecutive edges of a singular simplex
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory ANNS.AlgebraicTopology HomologicalComplex
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial

variable {X : Type} [TopologicalSpace X]

/-- In both expressions the four factors use edges 01, 12, 23, 34 in that order. -/
theorem rationalCocycle_four_edges (a b c d : (rationalCochains X).cycles 1) :
    rationalCocycle (rationalCupCycles (rationalCupCycles a b) (rationalCupCycles c d)) =
      rationalCocycle (rationalCupCycles a (rationalCupCycles (rationalCupCycles b c) d)) := by
  apply Subtype.ext
  funext s
  simp only [rationalCocycle_cup_apply, ← Functor.map_comp_apply, ← op_comp, mul_assoc]
  rfl

end ComplexGeometry.Singular
