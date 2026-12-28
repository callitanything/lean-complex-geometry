module

public import ComplexGeometry.Divisor.Restriction.DivisorQuotientMap
public import ComplexGeometry.Sheaf.InverseImage.Restriction.RestrictionCoefficientMap

/-!
# Holomorphic functions on a divisor with multiplicities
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

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} (s : L.sections) (Z : Set M)
  {P : Type} [AddCommGroup P] (c : P →+ ℂ)

/-- Restrict the ambient quotient to a subspace. Taking the zero set
of `s` for `Z` retains the full structure sheaf of the divisor. -/
abbrev divisorFunctions :
    AbSheaf (TopCat.of Z) :=
  (BaseMap.inv (Trace.incl (X := TopCat.of M) Z)).obj (additiveSheaf (divisorStructureModule s))

/-- Restriction to the ambient quotient followed by trace to a subspace. -/
abbrev divisorRestrictionMap :
    holomorphicAdditiveSheaf E M ⟶
      (BaseMap.push (Trace.incl (X := TopCat.of M) Z)).obj (divisorFunctions s Z) :=
  divisorQuotient s ≫ BaseMap.unit (Trace.incl (X := TopCat.of M) Z) _

def constantToDivisor :
    GX (TopCat.of Z) P ⟶ divisorFunctions s Z :=
  DirectImage.coefficientOnSubset (X := TopCat.of M) Z (constantToHolomorphic E M c ≫ divisorQuotient s)

set_option backward.isDefEq.respectTransparency false in
theorem constantToDivisor_square :
    constantToHolomorphic E M c ≫ divisorRestrictionMap s Z =
      BaseMap.constant (Trace.incl (X := TopCat.of M) Z) P ≫
        (BaseMap.push (Trace.incl (X := TopCat.of M) Z)).map (constantToDivisor s Z c) := by
  change constantToHolomorphic E M c ≫ (divisorQuotient s ≫
    BaseMap.unit (Trace.incl (X := TopCat.of M) Z) (additiveSheaf (divisorStructureModule s))) = _
  have h := DirectImage.coefficientOnSubset_square Z
    (constantToHolomorphic E M c ≫ divisorQuotient s)
  exact (Category.assoc _ _ _).symm.trans h

end LineCocycle

end ComplexGeometry
