module

public import ComplexGeometry.Topology.Cohomology.Integral.IntegralSheafPeriods
import ComplexGeometry.Topology.Cohomology.Integral.IntegralPeriodMultiple
import ComplexGeometry.Topology.Cohomology.Integral.IntegralPeriodInjection

/-!
# Clearing denominators in constant-sheaf cohomology in degree one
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

theorem injective_ofIntegralSheaf_one :
    Function.Injective (ofIntegralSheaf hX 1) := by
  exact (Singular.injective_withRationalCoefficients_one X).comp
    (SingularEdge.sheaf (X := TopCat.of X) hX ℤ 1).injective

theorem exists_multiple_ofIntegralSheaf [Module.Finite ℤ (IntegralHomology X 1)]
    (α : RationalCohomology X 1) :
    ∃ (n : ℕ) (_ : 0 < n) (x : Hs (GX (TopCat.of X) ℤ) 1),
      ofIntegralSheaf hX 1 x = n • α := by
  obtain ⟨n, hn, x, hx⟩ := Singular.exists_integral_multiple X α
  refine ⟨n, hn, (SingularEdge.sheaf (X := TopCat.of X) hX ℤ 1).symm x, ?_⟩
  change Singular.withRationalCoefficients X 1
    ((SingularEdge.sheaf (X := TopCat.of X) hX ℤ 1)
      ((SingularEdge.sheaf (X := TopCat.of X) hX ℤ 1).symm x)) = n • α
  rw [AddEquiv.apply_symm_apply]
  simpa only [Nat.cast_smul_eq_nsmul] using hx

end RationalCohomology

end ComplexGeometry
