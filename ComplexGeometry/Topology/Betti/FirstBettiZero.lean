module

import ComplexGeometry.Topology.Cohomology.Rational.RationalSheafComparison
import ComplexGeometry.Topology.Cohomology.Rational.RationalCohomologyRank
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantChangeInjection
public import ANNS.ChapterII.TopologicalComparisonCochains
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Vanishing of integral cohomology in degree one
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

variable (X : Type) [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  (hc : LocallyContractibleSpace X) (hb : bettiNumber X 1 = 0)

include hc hb

theorem subsingleton_constant_integer_one_of_firstBetti_zero :
    Subsingleton (Hs (GX (TopCat.of X) ℤ) 1) := by
  have hr : Module.rank ℚ (RationalCohomology X 1) = 0 := by
    rw [bettiNumber_eq_rank_rationalCohomology, Cardinal.toENat_eq_zero] at hb
    exact hb
  let : Subsingleton (RationalCohomology X 1) := (rank_zero_iff (R := ℚ)).mp hr
  let : Subsingleton (Hs (GX (TopCat.of X) ℚ) 1) := ⟨fun a b ↦
    (RationalCohomology.sheafEquiv hc 1).injective (Subsingleton.elim _ _)⟩
  have hi := injective_constant_coefficient_one
    (Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap Int.cast_injective (TopCat.of X)
  exact ⟨fun a b ↦ hi (Subsingleton.elim _ _)⟩

theorem subsingleton_singular_integer_one_of_firstBetti_zero :
    Subsingleton (SingularCohomology X ℤ 1) := by
  let : Subsingleton (Hs (GX (TopCat.of X) ℤ) 1) :=
    subsingleton_constant_integer_one_of_firstBetti_zero X hc hb
  exact ⟨fun a b ↦ (SingularEdge.sheaf (X := TopCat.of X) hc ℤ 1).symm.injective
    (Subsingleton.elim _ _)⟩

end ComplexGeometry
