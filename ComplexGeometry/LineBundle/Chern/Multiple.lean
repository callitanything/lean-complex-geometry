module

import ComplexGeometry.Topology.Cohomology.Linear.CohomologyLinearMap
import ComplexGeometry.Fibration.Canonical.Restriction.PuncturedChern
import ComplexGeometry.LineBundle.Euler.LineEulerKernel
public import ComplexGeometry.LineBundle.Chern.Comparison
public import ComplexGeometry.LineBundle.Euler.LineEulerClass
public import ComplexGeometry.Topology.Cohomology.Linear.AbelianGroups

/-!
# The exponential Chern class is a multiple of the Euler class

The tautological nonzero section of the pullback to the complement of
the zero section kills the exponential class. The exact sequence of the
Thom pair then works in integral cohomology.
-/

public section

open CategoryTheory Bundle TauCeti TopologicalSpace

namespace ComplexGeometry.LineCocycle

open Singular

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]
  (L : LineCocycle E M ι)

theorem exists_zsmul_eulerClass [ConnectedSpace M] [LocallyCompactSpace M]
    [SecondCountableTopology M] :
    ∃ c : ℤ, c • L.eulerClass = integralEvaluationEquiv M 2 L.firstChernLift := by
  apply (L.puncturedBundle_pullback_eq_zero_iff _).mp
  let p := zeroSectionComplProj ℂ L.bundleCore.Fiber
  refine (integralEvaluationEquiv_symm_pullback 2 p L.firstChern).symm.trans ?_
  rw [show ANNS.AlgebraicTopology.singularPullback ℤ p 2 L.firstChern = 0
    from L.puncturedBundle_firstChern, map_zero, map_zero]

end ComplexGeometry.LineCocycle
