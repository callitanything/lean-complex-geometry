module

public import ANNS.ChapterII.CechBaseSingular
public import ComplexGeometry.Topology.Cohomology.Integral.RationalPeriods
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback

/-!
# Natural rationalization from integral sheaf cohomology to singular cohomology
-/

@[expose] public noncomputable section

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

def ofIntegralSheaf (hX : LocallyContractibleSpace X) (n : ℕ) :
    Hs (GX (TopCat.of X) ℤ) n →+ RationalCohomology X n :=
  (Singular.withRationalCoefficients X n).toAddMonoidHom.comp
    (SingularEdge.sheaf (X := TopCat.of X) hX ℤ n).toAddMonoidHom

theorem ofIntegralSheaf_pullConstant (hX : LocallyContractibleSpace X)
    (hY : LocallyContractibleSpace Y) (f : C(Y, X)) {n : ℕ}
    (x : Hs (GX (TopCat.of X) ℤ) n) :
    ofIntegralSheaf hY n (BaseMap.pullConstant (TopCat.ofHom f) ℤ n x) =
      pullback f n (ofIntegralSheaf hX n x) := by
  have hn := BaseMap.sheaf_pull (TopCat.ofHom f) hX hY x
  change (SingularEdge.sheaf (X := TopCat.of Y) hY ℤ n)
      (BaseMap.pullConstant (TopCat.ofHom f) ℤ n x) =
    singularPullback ℤ f n ((SingularEdge.sheaf (X := TopCat.of X) hX ℤ n) x) at hn
  change Singular.withRationalCoefficients Y n
      ((SingularEdge.sheaf (X := TopCat.of Y) hY ℤ n)
        (BaseMap.pullConstant (TopCat.ofHom f) ℤ n x)) = _
  rw [hn, Singular.withRationalCoefficients_pullback]
  rfl

end RationalCohomology

end ComplexGeometry
