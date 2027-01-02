module

import ComplexGeometry.Topology.Betti.FirstBettiZero
import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure
import ComplexGeometry.Topology.FiberBundle.LocalProduct.ProductConstant
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis
public import ANNS.ChapterII.CechBaseSingular

/-!
# A constant map annihilates degree-one integral classes
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]

theorem pullConstant_integer_one_const (y : Y) (a : Hs (GX (TopCat.of Y) ℤ) 1) :
    BaseMap.pullConstant (TopCat.ofHom (ContinuousMap.const X y)) ℤ 1 a = 0 := by
  let i := ContinuousMap.const X (0 : ℂ)
  let j := ContinuousMap.const ℂ y
  have := subsingleton_firstHomology_of_simplyConnected ℂ
  have := subsingleton_constant_integer_one_of_firstBetti_zero ℂ
    (locallyContractible_of_real_model ℂ ℂ) (bettiNumber_eq_zero_of_subsingleton ℂ 1)
  change BaseMap.pullConstant (TopCat.ofHom (j.comp i)) ℤ 1 a = 0
  rw [pullConstant_comp, Subsingleton.elim (BaseMap.pullConstant (TopCat.ofHom j) ℤ 1 a) 0,
    map_zero]

end ComplexGeometry
