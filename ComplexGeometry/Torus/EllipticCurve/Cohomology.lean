module

import ComplexGeometry.Torus.FirstBetti
import ComplexGeometry.Manifold.Topology.CompactHomology
import ComplexGeometry.Topology.Cohomology.Rational.RationalCohomologyRank
public import ComplexGeometry.Topology.Cohomology.Rational.RationalComparison
public import Mathlib.Algebra.Module.ZLattice.Basic
import ComplexGeometry.Torus.Basic

/-!
# Rational cohomology of a one-dimensional complex torus
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]

theorem finiteDimensional_rationalCohomology_ellipticCurve (n : ℕ) :
    FiniteDimensional ℚ (RationalCohomology (AddAction.orbitRel.Quotient L ℂ) n) := by
  let : CompactSpace (AddAction.orbitRel.Quotient L ℂ) := compactSpace_complexTorus L
  apply (finiteDimensional_rationalCohomology_iff _ n).mpr
  apply (finiteDimensional_rationalHomology_iff _ n).mp
  exact finiteDimensional_rationalHomology_compact ℂ _ n

theorem finrank_rationalCohomology_ellipticCurve :
    Module.finrank ℚ (RationalCohomology (AddAction.orbitRel.Quotient L ℂ) 1) = 2 := by
  let : CompactSpace (AddAction.orbitRel.Quotient L ℂ) := compactSpace_complexTorus L
  have hb := (isComplexTorus_translationQuotient L).firstBettiNumber_eq
  have hf := bettiNumber_eq_finrank_rationalCohomology_compact ℂ (AddAction.orbitRel.Quotient L ℂ) 1
  have he : (Module.finrank ℚ (RationalCohomology (AddAction.orbitRel.Quotient L ℂ) 1) : ℕ∞) = 2 := by
    rw [← hf]
    simpa using hb
  exact_mod_cast he

end ComplexGeometry
