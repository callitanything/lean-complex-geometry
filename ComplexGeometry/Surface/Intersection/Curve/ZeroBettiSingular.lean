module

import ComplexGeometry.Surface.Intersection.Pairing.RationalVanishing
import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
import ComplexGeometry.AnalyticSet.Component.ContainedComponents
public import ComplexGeometry.AnalyticSet.AnalyticComponents
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection

/-! # Curves on compact surfaces with zero second Betti number -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open LineCocycle Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  (d : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
  {S T : Set X} (hS : IsAnalyticHypersurface E S) (hT : IsAnalyticHypersurface E T)

include d hb hS in
/-- Every reduced curve on such a surface has arithmetic genus one. -/
theorem IsAnalyticHypersurface.arithmeticGenus_eq_one_of_bettiNumber_eq_zero :
    hS.arithmeticGenus = 1 := by
  have hcan : (canonicalLine E X).intersectionNumber d hS.reducedLine = 0 :=
    (canonicalLine E X).intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero
      ((canonicalLine E X).rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb) d _
  have hself : hS.reducedLine.intersectionNumber d hS.reducedLine = 0 :=
    hS.reducedLine.intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero
      (hS.reducedLine.rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb) d _
  have h := LineCocycle.arithmeticGenus_adjunction d hS.isReduced_reducedSection.dense_nonzero
  rw [hcan,hself] at h
  change LineCocycle.arithmeticGenus hS.reducedSection = 1
  omega

include d hb hS hT in
/-- Distinct irreducible curves on such a surface are disjoint. -/
theorem IsAnalyticHypersurface.disjoint_of_irreducible_bettiNumber_eq_zero
    (hiS : IsIrreducibleAnalyticSubset E S) (hiT : IsIrreducibleAnalyticSubset E T)
    (hne : S ≠ T) : Disjoint S T := by
  have hn : ¬ S ⊆ T := by
    intro hsub
    have hm := hT.mem_components_of_irreducible hS hiS hsub
    exact hne (Subset.antisymm hsub (hm.2 ⟨hiT,Subset.rfl⟩ hsub))
  let D : LineCocycle.IsCompactDivisor hT.reducedSection :=
    ⟨hT.isReduced_reducedSection.dense_nonzero, by
      have he : {x | hT.reducedSection.val x = 0} = T :=
        Set.ext (fun x ↦ hT.isReduced_reducedSection.eq_zero_iff x)
      rw [he]
      exact hT.isAnalyticSubset.isClosed.isCompact⟩
  have hn' : ¬ S ⊆ {x | hT.reducedSection.val x = 0} := by
    intro hs
    apply hn
    intro x hx
    exact (hT.isReduced_reducedSection.eq_zero_iff x).mp (hs hx)
  have hf := D.finite_commonZeros_of_irreducible d hS.isReduced_reducedSection hiS hn'
  have hz : hT.reducedLine.intersectionNumber d hS.reducedLine = 0 :=
    hT.reducedLine.intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero
      (hT.reducedLine.rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb) d _
  have he := (LineCocycle.intersectionNumber_eq_zero_iff d
    hT.isReduced_reducedSection.dense_nonzero hf).mp hz
  rw [hT.commonZeros_reducedSection hS] at he
  exact (Set.disjoint_iff_inter_eq_empty.mpr he).symm
end ComplexGeometry
