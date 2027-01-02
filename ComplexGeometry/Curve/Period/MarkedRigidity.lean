module

import ComplexGeometry.Algebra.Period.Rigidity
import ComplexGeometry.Curve.Period.MarkedArea
import ComplexGeometry.Curve.Period.TopDimension
public import ComplexGeometry.Algebra.Period.LocalEquations
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Topology.Cohomology.Rational.RationalHomeomorph

/-!
# Constancy of period relations for marked compact curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RationalCohomology

variable {X I : Type} [TopologicalSpace X] [Fintype I]
  {Y : ℂ → Type} [∀ t, TopologicalSpace (Y t)] [∀ t, ChartedSpace ℂ (Y t)]
  [∀ t, IsManifold 𝓘(ℂ) ∞ (Y t)] [∀ t, T2Space (Y t)]
  [∀ t, CompactSpace (Y t)] [∀ t, ConnectedSpace (Y t)]

/-- Local equations need only imply that every vector in the kernel is
a holomorphic period relation. No regularity in the marking enters
the conclusion once the equations are given. -/
theorem PeriodKernel.HasEquations.eq_of_marked_curves
    {S : ℂ → Set (I → ℂ)} (hS : PeriodKernel.HasEquations S)
    (e : ∀ t : ℂ, Y t ≃ₜ X) {x : I → RationalCohomology X 1} (hx : LinearIndependent ℚ x)
    (h : ∀ t, ∀ z ∈ S t, ∑ i, z i • rationalToHolomorphic ℂ (Y t) 1
      (pullback (e t).toContinuousMap 1 (x i)) = 0) (t s : ℂ) : S t = S s := by
  obtain ⟨q⟩ := nonempty_rationalCohomology_two_curve (Y 0)
  let Q := (homeomorphPullback (e 0) 2).trans q
  exact hS.eq (fun r z hz hn ↦ periodArea_ne_zero_of_homeomorph (e r) Q hx hn (h r z hz)) t s

end ComplexGeometry
