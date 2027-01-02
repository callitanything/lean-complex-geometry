module

import ComplexGeometry.Algebra.AbelianGroup.BijectiveRangeMultiples
import ComplexGeometry.Topology.Cohomology.Integral.IntegralSheafLift
public import ANNS.ChapterII.CechBaseSingular
public import ComplexGeometry.Algebra.AbelianGroup.IntegerBasisPair
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback

/-!
# Checking rational pullbacks with two integral classes
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

variable {F T : Type} [TopologicalSpace F] [T2Space F] [ParacompactSpace F]
  [TopologicalSpace T] [T2Space T] [ParacompactSpace T]
  [Module.Finite ℤ (IntegralHomology F 1)] [FiniteDimensional ℚ (RationalCohomology T 1)]
  (hF : LocallyContractibleSpace F) (hT : LocallyContractibleSpace T)
  (f : C(F, T)) {g d : Hs (GX (TopCat.of F) ℤ) 1}

include hF hT in
theorem bijective_rationalPullback_of_basis_multiples
    (ht : Module.finrank ℚ (RationalCohomology T 1) ≤ 2)
    (h : IsIntegerBasisPair g d) {n : ℕ} (hn : 0 < n)
    (a b : Hs (GX (TopCat.of T) ℤ) 1)
    (hx : BaseMap.pullConstant (TopCat.ofHom f) ℤ 1 a = n • g)
    (hy : BaseMap.pullConstant (TopCat.ofHom f) ℤ 1 b = n • d) :
    Function.Bijective (RationalCohomology.pullback f 1) := by
  apply h.bijective_of_multiples_mem_range (RationalCohomology.ofIntegralSheaf hF 1)
    (RationalCohomology.pullback f 1) ht (RationalCohomology.injective_ofIntegralSheaf_one hF)
    (RationalCohomology.exists_multiple_ofIntegralSheaf hF) hn
  · refine ⟨RationalCohomology.ofIntegralSheaf hT 1 a, ?_⟩
    rw [← RationalCohomology.ofIntegralSheaf_pullConstant hT hF f a, hx, map_nsmul]
  · refine ⟨RationalCohomology.ofIntegralSheaf hT 1 b, ?_⟩
    rw [← RationalCohomology.ofIntegralSheaf_pullConstant hT hF f b, hy, map_nsmul]

end ComplexGeometry
