module

public import ComplexGeometry.Manifold.SphereCharts
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

/-!
# Comparing the two atlases on the Riemann sphere

The preferred charts agree as open partial homeomorphisms, including
their values off the source and the target. This also identifies the
two charted space structures.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

theorem affine_eq_affineChart : affine = OnePoint.affineChart := by
  apply OpenPartialHomeomorph.ext
  · intro x
    induction x using OnePoint.rec with
    | infty => simp [affine]
    | coe z => simp
  · intro z
    simp
  · change ({infinity}ᶜ : Set RiemannSphere) = _
    rw [OnePoint.affineChart_source]

theorem atInfinity_eq_invChart : atInfinity = OnePoint.invChart := by
  apply OpenPartialHomeomorph.ext
  · intro x
    induction x using OnePoint.rec with
    | infty => simp
    | coe z => simp
  · intro z
    rw [atInfinity_symm]
    by_cases hz : z = 0
    · subst z
      simp [reciprocal_zero]
    · rw [reciprocal_coe hz, OnePoint.invChart_symm_of_ne_zero hz]
  · ext x
    simp [mem_atInfinity_source, OnePoint.invChart_source]

theorem sphereCharts_eq_onePoint : sphereCharts =
    (OnePoint.instChartedSpace : ChartedSpace ℂ (OnePoint ℂ)) := by
  apply ChartedSpace.ext
  · change ({affine, atInfinity} : Set (OpenPartialHomeomorph RiemannSphere ℂ)) =
      {OnePoint.affineChart, OnePoint.invChart}
    rw [affine_eq_affineChart, atInfinity_eq_invChart]
  · funext x
    induction x using OnePoint.rec with
    | infty =>
      change atInfinity = OnePoint.invChart
      exact atInfinity_eq_invChart
    | coe z =>
      change affine = OnePoint.affineChart
      exact affine_eq_affineChart

end ComplexGeometry.RiemannSphere
