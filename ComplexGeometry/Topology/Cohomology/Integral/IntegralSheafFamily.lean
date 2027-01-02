module

import ComplexGeometry.Algebra.AbelianGroup.CommonMultiple
import ComplexGeometry.Topology.Cohomology.Integral.IntegralSheafLift
public import ComplexGeometry.Topology.Cohomology.Integral.IntegralSheafPeriods

/-!
# A common denominator for a finite family of rational cohomology classes
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace RationalCohomology

variable {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  (hX : LocallyContractibleSpace X)

theorem exists_common_multiple_ofIntegralSheaf [Module.Finite ℤ (IntegralHomology X 1)]
    {ι : Type*} [Finite ι] (α : ι → RationalCohomology X 1) :
    ∃ (n : ℕ) (_ : 0 < n) (x : ι → Hs (GX (TopCat.of X) ℤ) 1),
      ∀ i, ofIntegralSheaf hX 1 (x i) = n • α i := by
  exact exists_common_positive_multiple (ofIntegralSheaf hX 1) α
    (fun i ↦ exists_multiple_ofIntegralSheaf hX (α i))

end RationalCohomology

end ComplexGeometry
