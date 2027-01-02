module

import ComplexGeometry.Topology.Cohomology.Integral.IntegralSheafLift
public import ComplexGeometry.Topology.Cohomology.Integral.IntegralSheafPeriods

/-!
# Recovering an integral pullback after clearing denominators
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

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]

theorem pullConstant_eq_nsmul_of_pullback
    (hX : LocallyContractibleSpace X) (hY : LocallyContractibleSpace Y)
    (f : C(Y, X)) {α : RationalCohomology X 1}
    {x : Hs (GX (TopCat.of X) ℤ) 1} {y : Hs (GX (TopCat.of Y) ℤ) 1}
    {n : ℕ} (hx : ofIntegralSheaf hX 1 x = n • α)
    (hy : pullback f 1 α = ofIntegralSheaf hY 1 y) :
    BaseMap.pullConstant (TopCat.ofHom f) ℤ 1 x = n • y := by
  apply injective_ofIntegralSheaf_one hY
  rw [ofIntegralSheaf_pullConstant hX hY f x, hx, map_nsmul, hy, map_nsmul]

end RationalCohomology

end ComplexGeometry
