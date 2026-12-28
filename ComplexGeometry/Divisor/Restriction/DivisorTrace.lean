module

public import ComplexGeometry.Divisor.Structure.DivisorFunctions
public import ComplexGeometry.Divisor.Restriction.DivisorReduction

/-!
# Reduction from the full structure sheaf to locally extendible functions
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

variable (hd : Dense {x | s.val x ≠ 0}) (hz : ∀ x ∈ Z, s.val x = 0)

def divisorToReduced :
    divisorFunctions s Z ⟶ (holomorphicRestrictions E Z).sheaf :=
  BaseMap.adjoint (Trace.incl (X := TopCat.of M) Z) (divisorReduction s Z hd hz)

set_option backward.isDefEq.respectTransparency false in
theorem divisorRestrictionMap_comp_divisorToReduced :
    divisorRestrictionMap s Z ≫
      (BaseMap.push (Trace.incl (X := TopCat.of M) Z)).map (divisorToReduced s Z hd hz) =
    (locallyExtends_inclusion E Z).restrictionMap := by
  have hu : BaseMap.unit (Trace.incl (X := TopCat.of M) Z) _ ≫
      (BaseMap.push (Trace.incl (X := TopCat.of M) Z)).map
        (BaseMap.adjoint (Trace.incl (X := TopCat.of M) Z) (divisorReduction s Z hd hz)) =
      divisorReduction s Z hd hz :=
    ((BaseMap.adj (Trace.incl (X := TopCat.of M) Z)).homEquiv _ _).apply_symm_apply
      (divisorReduction s Z hd hz)
  change divisorQuotient s ≫ (BaseMap.unit (Trace.incl (X := TopCat.of M) Z) _ ≫
    (BaseMap.push (Trace.incl (X := TopCat.of M) Z)).map
      (BaseMap.adjoint (Trace.incl (X := TopCat.of M) Z) (divisorReduction s Z hd hz))) = _
  exact (congrArg (fun f ↦ divisorQuotient s ≫ f) hu).trans
    (divisorQuotient_comp_divisorReduction s Z hd hz)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem constantToDivisor_comp_divisorToReduced :
    constantToDivisor s Z c ≫ divisorToReduced s Z hd hz = constantToRestrictions E Z c := by
  change DirectImage.coefficientOnSubset Z (constantToHolomorphic E M c ≫ divisorQuotient s) ≫
    BaseMap.adjoint (Trace.incl (X := TopCat.of M) Z) (divisorReduction s Z hd hz) = _
  apply DirectImage.coefficientOnSubset_comp Z (constantToHolomorphic E M c ≫ divisorQuotient s)
    (divisorReduction s Z hd hz) (constantToRestrictions E Z c)
  rw [Category.assoc, divisorQuotient_comp_divisorReduction]
  ext U t
  rfl

end LineCocycle

end ComplexGeometry
