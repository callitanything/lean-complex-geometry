module

import ComplexGeometry.Curve.Sphere.ChartComparison
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.RiemannRoch
import TauCeti.Geometry.Manifold.Complex.Analytic
public import ComplexGeometry.Curve.Sphere.Charts
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Finite holomorphic maps from compact curves to the Riemann sphere
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

private theorem exists_finite_onePoint_map_of_connected (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B] [CompactSpace B] [T2Space B] [ConnectedSpace B] :
    ∃ f : B → OnePoint ℂ, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f ∧
      Surjective f ∧ ∀ y, (f ⁻¹' {y}).Finite := by
  obtain ⟨F,_⟩ :=
    TauCeti.RiemannSurface.exists_finiteHolomorphicMap_degree_le_analyticGenus_add_one
      (X := B)
  exact ⟨F, F.holomorphic.contMDiff, F.surjective, F.finite_fiber⟩

open scoped RiemannSphere

theorem exists_finite_sphere_map_of_connected (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B] [CompactSpace B] [T2Space B] [ConnectedSpace B] :
    ∃ f : B → RiemannSphere, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f ∧
      Surjective f ∧ ∀ y, (f ⁻¹' {y}).Finite := by
  rw [RiemannSphere.sphereCharts_eq_onePoint]
  exact exists_finite_onePoint_map_of_connected B

end ComplexGeometry
