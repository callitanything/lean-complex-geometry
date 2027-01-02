module

import ComplexGeometry.Topology.Cohomology.Rational.AreaPullback
import ComplexGeometry.Algebra.Period.FiniteMatrices
public import ComplexGeometry.Algebra.Period.BasisAction
public import ComplexGeometry.Algebra.Period.LocalEquations
public import ComplexGeometry.Topology.Cohomology.Rational.PeriodCup

/-!
# Finitely many pullbacks preserving a definite space of relations
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.RationalCohomology

open Module PeriodKernel

variable {X I : Type} [TopologicalSpace X] [Fintype I]
  [Module.Finite ℤ (IntegralHomology X 2)]
  (q : RationalCohomology X 2 ≃ₗ[ℚ] ℚ)
  (x : Basis I ℚ (RationalCohomology X 1))

/-- The parameter space need only supply the kernel at the chosen point.
No assumption on the cardinality of the family of homeomorphisms enters. -/
theorem finite_period_pullbacks {S : ℂ → Set (I → ℂ)}
    (hS : HasEquations S) (t : ℂ)
    (hn : ∀ v ∈ S t, v ≠ 0 → periodArea (fun i j ↦ q (periodCup X (x i) (x j))) v ≠ 0)
    {W : Type*} (e : W → (X ≃ₜ X))
    (hint : ∀ w i j, ∃ a : ℤ, x.repr (pullback (e w).toContinuousMap 1 (x j)) i = (a : ℚ))
    (hp : ∀ w z, z ∈ S t → transform (columns x (pullback (e w).toContinuousMap 1)) z ∈ S t) :
    (Set.range fun w ↦ pullback (e w).toContinuousMap 1).Finite := by
  obtain ⟨J,hJ,A,hd,_,he⟩ := hS t
  have h := finite_integral_stabilizer (A := A t)
    (fun v hv ↦ hn v ((he.self_of_nhds v).mpr hv)) hd
  apply (h.preimage (columns_injective x).injOn).subset
  rintro _ ⟨w,rfl⟩
  exact ⟨hint w, fun z hz ↦ (he.self_of_nhds _).mp (hp w z ((he.self_of_nhds _).mpr hz)),
    abs_periodArea_pullback q x (e w)⟩

end ComplexGeometry.RationalCohomology
