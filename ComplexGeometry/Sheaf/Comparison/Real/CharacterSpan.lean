module

import ComplexGeometry.Topology.Period.Character.IntegralSpanning
public import ComplexGeometry.Sheaf.Comparison.Real.RealPeriodImage
public import ComplexGeometry.Sheaf.Comparison.Real.SingularHolomorphic
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis
import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientScalar

/-!
# An integral spanning set for the image of real periods
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (X : Type) [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [ParacompactSpace X]

theorem mem_realPeriodImage_iff_singular {q : ℕ} (y : holomorphicCohomology E X q) :
    y ∈ realPeriodImage E X q ↔
      ∃ v, singularToHolomorphic E X Complex.ofRealHom.toAddMonoidHom q v = y := by
  let e := SingularEdge.sheaf (X := TopCat.of X) (locallyContractible_of_real_model E X) ℝ q
  rw [mem_realPeriodImage_iff]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨e x,?_⟩
    change constantHolomorphicClass E X Complex.ofRealHom.toAddMonoidHom q (e.symm (e x)) = _
    rw [AddEquiv.symm_apply_apply]
  · rintro ⟨v,rfl⟩
    exact ⟨e.symm v,rfl⟩

theorem exists_spanning_realPeriods [Module.Finite ℤ (IntegralHomology X 1)] :
    ∃ u : Fin (finrank ℤ (IntegralHomology X 1)) → holomorphicCohomology E X 1,
      realPeriodImage E X 1 ≤ Submodule.span ℝ (range u) := by
  obtain ⟨u,hu⟩ := Singular.exists_integral_spanning_classes X ℝ
  let f i := singularToHolomorphic E X (Int.castRingHom ℂ).toAddMonoidHom 1 (u i)
  refine ⟨f,fun y hy ↦ ?_⟩
  obtain ⟨v,rfl⟩ := (mem_realPeriodImage_iff_singular E X y).mp hy
  obtain ⟨c,hc⟩ := hu v
  rw [hc,map_sum]
  apply Submodule.sum_mem
  intro i _
  have he : Complex.ofRealHom.toAddMonoidHom.comp (c i).toAddMonoidHom =
      (c i 1 : ℂ) • (Int.castRingHom ℂ).toAddMonoidHom := by
    ext
    simp
  change singularToHolomorphic E X Complex.ofRealHom.toAddMonoidHom 1
    (ANNS.Integral.SimplicialCochains.ordinaryCoefficientMap
      (ANNS.SmallSingular.singular (TopCat.of X)) (c i) 1 (u i)) ∈ _
  rw [singularToHolomorphic_coeff,he,singularToHolomorphic_smul]
  exact Submodule.smul_mem _ (c i 1) (Submodule.subset_span (mem_range_self i))

end ComplexGeometry
