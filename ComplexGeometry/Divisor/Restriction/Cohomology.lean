module

public import ComplexGeometry.Divisor.Restriction.DivisorTrace

/-!
# Restriction of holomorphic cohomology to a divisor with multiplicities
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

namespace LineCocycle

set_option backward.isDefEq.respectTransparency false

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} (s : L.sections) (Z : Set M)
  {P : Type} [AddCommGroup P] (c : P →+ ℂ)

/-- Restriction through the quotient by the full divisor ideal. -/
def divisorRestriction (q : ℕ) :
    holomorphicCohomology E M q →+ Hs (divisorFunctions s Z) q :=
  BaseMap.pullSheaf (Trace.incl (X := TopCat.of M) Z) (divisorRestrictionMap s Z) q

theorem divisorRestriction_constant (q : ℕ) (x : Hs (GX (TopCat.of M) P) q) :
    divisorRestriction s Z q (Sheaf.H.map (constantToHolomorphic E M c) q x) =
      Sheaf.H.map (constantToDivisor s Z c) q
        (BaseMap.pullConstant (Trace.incl (X := TopCat.of M) Z) P q x) := by
  exact BaseMap.pullSheaf_square (Trace.incl (X := TopCat.of M) Z)
    (BaseMap.constant (Trace.incl (X := TopCat.of M) Z) P) (divisorRestrictionMap s Z)
    (constantToHolomorphic E M c) (constantToDivisor s Z c) (constantToDivisor_square s Z c) x

variable (hd : Dense {x | s.val x ≠ 0}) (hz : ∀ x ∈ Z, s.val x = 0)

theorem divisorRestriction_reduction (q : ℕ) (x : holomorphicCohomology E M q) :
    Sheaf.H.map (divisorToReduced s Z hd hz) q (divisorRestriction s Z q x) =
      holomorphicRestriction E Z q x := by
  have he : (𝟙 (holomorphicAdditiveSheaf E M)) ≫
      (locallyExtends_inclusion E Z).restrictionMap =
      divisorRestrictionMap s Z ≫ (BaseMap.push (Trace.incl (X := TopCat.of M) Z)).map
        (divisorToReduced s Z hd hz) := by
    rw [Category.id_comp, divisorRestrictionMap_comp_divisorToReduced]
  have hh := BaseMap.pullSheaf_square (Trace.incl (X := TopCat.of M) Z)
    (divisorRestrictionMap s Z) (locallyExtends_inclusion E Z).restrictionMap
    (𝟙 (holomorphicAdditiveSheaf E M)) (divisorToReduced s Z hd hz) he x
  rw [Sheaf.H.map_id_apply] at hh
  exact hh.symm

include hd hz in
theorem divisorRestriction_ne_zero (q : ℕ) (x : holomorphicCohomology E M q)
    (h : holomorphicRestriction E Z q x ≠ 0) :
    divisorRestriction s Z q x ≠ 0 := by
  intro he
  apply h
  rw [← divisorRestriction_reduction s Z hd hz, he, map_zero]

end LineCocycle

end ComplexGeometry
