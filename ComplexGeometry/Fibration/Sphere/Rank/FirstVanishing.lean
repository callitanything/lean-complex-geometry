module

import ComplexGeometry.Curve.Sphere.LineBundle.Picard
import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Curve.Sphere.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import ComplexGeometry.LineBundle.Twist.Basic

/-!
# The first cohomology of the structure sheaf of the Riemann sphere
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RiemannSphere

open LineCocycle

/-- Line bundles of degree at least minus one have no first cohomology on the sphere. -/
theorem subsingleton_cohomology_one_of_neg_one_le_degree {ι : Type*}
    (L : LineCocycle ℂ RiemannSphere ι) (hd : -1 ≤ L.degree) :
    Subsingleton (L.cohomology 1) := by
  apply L.subsingleton_cohomology_one_of_degree_gt
  rw [← LineCocycle.degree_canonicalLine RiemannSphere, RiemannSphere.degree_canonicalLine]
  omega

theorem subsingleton_holomorphicCohomology_one :
    Subsingleton (holomorphicCohomology ℂ RiemannSphere 1) := by
  let L := (canonicalLine ℂ RiemannSphere).power 0
  have hd : -1 ≤ L.degree := by simp [L]
  let : Subsingleton (L.cohomology 1) := subsingleton_cohomology_one_of_neg_one_le_degree L hd
  let e := (canonicalLineCohomologyEquiv ℂ RiemannSphere 0 1).trans
    (moduleCohomologyEquiv 1 (canonicalPowerZeroIso ℂ RiemannSphere))
  exact (Equiv.subsingleton_congr e.toEquiv).mp inferInstance

end RiemannSphere

end ComplexGeometry
