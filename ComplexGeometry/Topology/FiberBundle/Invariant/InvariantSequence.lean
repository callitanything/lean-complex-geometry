module

public import ComplexGeometry.Topology.FiberBundle.Invariant.InvariantCohomology
import ComplexGeometry.Topology.FiberBundle.Invariant.InvariantExtension
import ComplexGeometry.Topology.FiberBundle.Exact.ProductKernel
import ComplexGeometry.Topology.FiberBundle.Exact.LocalProductLoops
public import ComplexGeometry.Topology.Plane.PlaneCover
import ComplexGeometry.Topology.Cohomology.Linear.CompatibleFunctionals
import ComplexGeometry.Topology.Homotopy.HomotopicMaps

/-!
# The degree-one exact sequence for a base covered by two planes
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

namespace HasLocalProducts

open RationalCohomology

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {a : B} [T2Space X] [CompactSpace ↥(p ⁻¹' {a})]
  (h : HasLocalProducts p) (D : PlaneCover a)

include D in
theorem range_restriction_eq_invariantCohomology :
    LinearMap.range (pullback (ContinuousMap.subtypeVal (p ⁻¹' {a})) 1) =
      h.invariantCohomology a 1 := by
  ext α
  constructor
  · rintro ⟨β, rfl⟩
    exact h.pullback_mem_invariantCohomology β
  · intro hα
    have hperiod : periods ↥(p ⁻¹' {a}) 1 α ∈ h.invariantPeriods a 1 := hα
    obtain ⟨L, hL⟩ := (h.exists_extension_iff_mem_invariantPeriods D _).mpr hperiod
    refine ⟨(periods X 1).symm L, ?_⟩
    apply (periods ↥(p ⁻¹' {a}) 1).injective
    rw [periods_pullback, LinearEquiv.apply_symm_apply, hL]

variable [PathConnectedSpace ↥(p ⁻¹' {a})]

include h D

theorem ker_restriction_eq_range :
    LinearMap.ker (pullback (ContinuousMap.subtypeVal (p ⁻¹' {a})) 1) =
      LinearMap.range (pullback p 1) := by
  ext α
  constructor
  · intro hα
    have hres : pullback (ContinuousMap.subtypeVal (p ⁻¹' {a})) 1 α = 0 := hα
    have hker : ∀ z, RationalHomology.map p 1 z = 0 → periods X 1 α z = 0 := by
      intro z hz
      obtain ⟨w, hw⟩ := (h.mem_range_fiber_iff D z).mpr hz
      rw [← hw]
      have hh := congrArg (fun L ↦ L w) (periods_pullback (ContinuousMap.subtypeVal (p ⁻¹' {a})) α)
      rw [hres, map_zero] at hh
      exact hh.symm
    obtain ⟨L, hL⟩ := exists_functional_of_ker_le (RationalHomology.map p 1) (periods X 1 α) hker
    refine ⟨(periods B 1).symm L, ?_⟩
    apply (periods X 1).injective
    rw [periods_pullback, LinearEquiv.apply_symm_apply, hL]
  · rintro ⟨β, rfl⟩
    change pullback (ContinuousMap.subtypeVal (p ⁻¹' {a})) 1 (pullback p 1 β) = 0
    apply (periods ↥(p ⁻¹' {a}) 1).injective
    rw [periods_pullback, periods_pullback, map_zero]
    ext z
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [RationalHomology.map_comp_apply]
    have hp : p.comp (ContinuousMap.subtypeVal (p ⁻¹' {a})) = ContinuousMap.const _ a := by
      ext x
      exact x.property
    rw [hp, RationalHomology.map_const_one]
    simp

omit [T2Space X] [CompactSpace ↥(p ⁻¹' {a})] in
theorem injective_pullback : Injective (pullback p 1) := by
  let : PathConnectedSpace B := D.pathConnectedSpace
  exact injective_pullback_one (h.surjective_firstHomology a)

end HasLocalProducts

end ComplexGeometry
