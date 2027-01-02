module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
public import ANNS.ChapterII.CechBaseSingular
import ComplexGeometry.Sheaf.Comparison.Real.SingularHolomorphic

/-!
# The constant sheaf and singular cohomology with rational coefficients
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

/-- Passage from the locally constant rational sheaf to singular cohomology
with rational chains. -/
def sheafEquiv (hX : LocallyContractibleSpace X) (n : ℕ) :
    Hs (GX (TopCat.of X) ℚ) n ≃+ RationalCohomology X n :=
  (SingularEdge.sheaf (X := TopCat.of X) hX ℚ n).trans
    (rationalCohomologyEquiv X n).symm.toAddEquiv

theorem sheafEquiv_pullConstant (hX : LocallyContractibleSpace X)
    (hY : LocallyContractibleSpace Y) (f : C(Y, X)) {n : ℕ}
    (x : Hs (GX (TopCat.of X) ℚ) n) :
    sheafEquiv hY n (BaseMap.pullConstant (TopCat.ofHom f) ℚ n x) =
      pullback f n (sheafEquiv hX n x) := by
  apply (rationalCohomologyEquiv Y n).injective
  rw [rationalCohomologyEquiv_pullback]
  have hn := BaseMap.sheaf_pull (TopCat.ofHom f) hX hY x
  change (SingularEdge.sheaf (X := TopCat.of Y) hY ℚ n)
      (BaseMap.pullConstant (TopCat.ofHom f) ℚ n x) =
    singularPullback ℚ f n ((SingularEdge.sheaf (X := TopCat.of X) hX ℚ n) x) at hn
  simpa [sheafEquiv] using hn

end RationalCohomology

end ComplexGeometry
