module

import ComplexGeometry.Topology.Cohomology.Rational.RationalSheafComparison
public import ANNS.ChapterII.CechBaseSingular
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback

/-!
# Transferring injectivity to rational constant-sheaf cohomology
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

theorem injective_pullConstant_of_rationalPullback
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]
    (hx : LocallyContractibleSpace X) (hy : LocallyContractibleSpace Y)
    (f : C(Y, X)) {n : ℕ} (h : Injective (RationalCohomology.pullback f n)) :
    Injective (BaseMap.pullConstant (TopCat.ofHom f) ℚ n) := by
  intro α β he
  apply (RationalCohomology.sheafEquiv hx n).injective
  apply h
  rw [← RationalCohomology.sheafEquiv_pullConstant hx hy f,
    ← RationalCohomology.sheafEquiv_pullConstant hx hy f, he]

end ComplexGeometry
