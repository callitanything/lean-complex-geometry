module

import ComplexGeometry.Topology.Cohomology.Integral.IntegralSheafFamily
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
public import ComplexGeometry.Topology.Cohomology.Integral.IntegralSheafPeriods
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# Compatibility of integral and rational period classes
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

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [ParacompactSpace X]

theorem rationalToHolomorphic_ofIntegralSheaf (hX : LocallyContractibleSpace X) (n : ℕ)
    (x : Hs (GX (TopCat.of X) ℤ) n) :
    rationalToHolomorphic E X n (RationalCohomology.ofIntegralSheaf hX n x) =
      integralHolomorphicClass E X n x := by
  let e := SingularEdge.sheaf (X := TopCat.of X) hX ℤ n
  change rationalToHolomorphic E X n (Singular.withRationalCoefficients X n (e x)) = _
  rw [rationalToHolomorphic_integral]
  change integralHolomorphicClass E X n (e.symm (e x)) = _
  rw [AddEquiv.symm_apply_apply]

theorem exists_integral_period_family [Module.Finite ℤ (IntegralHomology X 1)]
    {ι : Type*} [Finite ι] (v : ι → RationalCohomology X 1) :
    ∃ (n : ℕ) (_ : 0 < n) (x : ι → Hs (GX (TopCat.of X) ℤ) 1),
      ∀ i, integralHolomorphicClass E X 1 (x i) = n • rationalToHolomorphic E X 1 (v i) := by
  let hX := locallyContractible_of_real_model E X
  obtain ⟨n,hn,x,hx⟩ := RationalCohomology.exists_common_multiple_ofIntegralSheaf hX v
  refine ⟨n,hn,x,fun i ↦ ?_⟩
  rw [← rationalToHolomorphic_ofIntegralSheaf E hX, hx, map_nsmul]

end ComplexGeometry
