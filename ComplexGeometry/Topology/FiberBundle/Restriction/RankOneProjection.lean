module

import ComplexGeometry.Topology.FiberBundle.Exact.ProductKernel
import ComplexGeometry.Topology.Cohomology.Rational.RationalCohomologyRank
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
public import ComplexGeometry.Topology.Plane.PlaneCover
import ComplexGeometry.Topology.Homotopy.HomotopicMaps

/-!
# Fiber surjectivity after filling a class projecting nontrivially to a rank-one base
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B Y : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
  {p : C(X, B)} {a : B} [T2Space X] [CompactSpace ↥(p ⁻¹' {a})]
  [PathConnectedSpace ↥(p ⁻¹' {a})] (h : HasLocalProducts p) (D : PlaneCover a)
  (j : C(X, Y))

include h D in
theorem HasLocalProducts.surjective_fiber_of_rank_one (hb : bettiNumber B 1 = 1)
    (hj : Surjective (RationalHomology.map j 1))
    (hz : ∃ z : RationalHomology X 1,
      RationalHomology.map j 1 z = 0 ∧ RationalHomology.map p 1 z ≠ 0) :
    Surjective (RationalHomology.map (j.comp (ContinuousMap.subtypeVal (p ⁻¹' {a}))) 1) := by
  let : FiniteDimensional ℚ (RationalHomology B 1) :=
    (finiteDimensional_rationalHomology_iff B 1).mpr (by rw [hb]; simp)
  have hdim : Module.finrank ℚ (RationalHomology B 1) = 1 := by
    have hh := bettiNumber_eq_finrank_rational B 1
    rw [hb] at hh
    exact_mod_cast hh.symm
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hdim
  obtain ⟨z, hjz, hpz⟩ := hz
  intro y
  obtain ⟨w, hw⟩ := hj y
  have hez : e.symm (RationalHomology.map p 1 z) ≠ 0 := by
    intro hh
    apply hpz
    apply e.symm.injective
    simpa using hh
  let c : ℚ := e.symm (RationalHomology.map p 1 w) / e.symm (RationalHomology.map p 1 z)
  have hc : c • RationalHomology.map p 1 z = RationalHomology.map p 1 w := by
    apply e.symm.injective
    simp only [map_smul, smul_eq_mul, c, div_mul_cancel₀ _ hez]
  have hk : RationalHomology.map p 1 (w - c • z) = 0 := by
    rw [map_sub, map_smul, hc, sub_self]
  obtain ⟨v, hv⟩ := (h.mem_range_fiber_iff D (w - c • z)).mpr hk
  refine ⟨v, ?_⟩
  rw [← RationalHomology.map_comp_apply, hv, map_sub, map_smul, hjz, smul_zero, sub_zero, hw]

end ComplexGeometry
