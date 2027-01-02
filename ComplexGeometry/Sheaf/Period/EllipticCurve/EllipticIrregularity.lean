module

import ComplexGeometry.Curve.Topology.CurveBetti
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
public import ComplexGeometry.Curve.RiemannRoch.Basic
import ComplexGeometry.Torus.Basic
import ComplexGeometry.Torus.FirstBetti

/-!
# Irregularity of an elliptic curve presented as a lattice quotient
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B]

theorem finrank_holomorphicCohomology_one_curve :
    finrank ℂ (holomorphicCohomology ℂ B 1) = curveGenus B := by
  exact (moduleCohomologyEquiv 1 (LineCocycle.trivialModuleIso ℂ B)).finrank_eq.symm

theorem finrank_holomorphicCohomology_one_ellipticQuotient
    (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L] :
    finrank ℂ (holomorphicCohomology ℂ (EllipticQuotient L) 1) = 1 := by
  let : CompactSpace (EllipticQuotient L) := compactSpace_complexTorus L
  rw [finrank_holomorphicCohomology_one_curve]
  have h := firstBettiNumber_eq_two_mul_curveGenus (EllipticQuotient L)
  have ht := (isComplexTorus_translationQuotient L).firstBettiNumber_eq
  rw [ht] at h
  norm_num at h
  have hh : 2 * curveGenus (EllipticQuotient L) = 2 := by exact_mod_cast h.symm
  omega

end ComplexGeometry
