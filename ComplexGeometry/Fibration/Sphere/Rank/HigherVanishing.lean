module

import ComplexGeometry.Sheaf.Stein.SteinChart
import ComplexGeometry.Sheaf.Stein.TwoOpenVanishing
import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Sheaf.Coherent.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Manifold.Canonical.Coordinates.ChartFrame
import Oka.SteinIntersections

/-!
# Vanishing above degree one on the Riemann sphere
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Oka CategoryTheory

namespace RiemannSphere

theorem affine_chart_cover :
    chartOpen ℂ (↑(0 : ℂ) : RiemannSphere) ⊔ chartOpen ℂ infinity = ⊤ := by
  ext x
  change (x ∈ (chartAt ℂ (↑(0 : ℂ) : RiemannSphere)).source ∨
    x ∈ (chartAt ℂ infinity).source) ↔ True
  rw [chartAt_coe, chartAt_infinity]
  simp only [mem_atInfinity_source, iff_true]
  by_cases hx : x = infinity
  · right
    rw [hx]
    exact Ne.symm (OnePoint.coe_ne_infty (0 : ℂ))
  · left
    exact hx

/-- Every coherent analytic sheaf on the Riemann sphere has vanishing
cohomology in degrees at least two. -/
theorem subsingleton_moduleCohomology_add_two
    {A : SheafOfModules.{0} (holomorphicStructureSheaf ℂ RiemannSphere)}
    (h : IsCoherent A) (n : ℕ) :
    Subsingleton (moduleCohomology A (n + 2)) := by
  let : LocallyCompactSpace RiemannSphere := ChartedSpace.locallyCompactSpace ℂ RiemannSphere
  let : SecondCountableTopology RiemannSphere := ChartedSpace.secondCountable_of_sigmaCompact ℂ RiemannSphere
  have h₁ := steinOpen_of_chart_target_eq_univ (E := ℂ) (↑(0 : ℂ) : RiemannSphere) (by simp [affine])
  have h₂ := steinOpen_of_chart_target_eq_univ (E := ℂ) infinity (by simp)
  exact subsingleton_of_acyclic_pair (h₁.acyclic h) (h₂.acyclic h) ((h₁.inter h₂).acyclic h)
    affine_chart_cover n

theorem subsingleton_holomorphicCohomology_two :
    Subsingleton (holomorphicCohomology ℂ RiemannSphere 2) := by
  simpa using (subsingleton_moduleCohomology_add_two
    (isCoherent_structureSheaf ℂ RiemannSphere) 0)

end RiemannSphere

end ComplexGeometry
