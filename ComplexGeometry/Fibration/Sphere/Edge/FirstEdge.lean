module

public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
import ComplexGeometry.Fibration.Sphere.Rank.HigherVanishing
import ComplexGeometry.Fibration.Sphere.Rank.FirstVanishing
import ComplexGeometry.Sheaf.DirectImage.Curve.CurveUnitImage
public import ComplexGeometry.Curve.Sphere.Charts

/-!
# Leray in degree one over the Riemann sphere
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [PreconnectedSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hs : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hpr hs hc

omit [T2Space X] in
/-- For a proper surjection with connected regular fibers, the edge map to
global sections over the sphere is a linear isomorphism in degree one. -/
theorem bijective_holomorphicFirstEdge_sphere :
    Bijective (holomorphicFirstEdge hp) := by
  have h₁ := subsingleton_cohomology_curveDirectImage hp hpr hs hc
    RiemannSphere.subsingleton_holomorphicCohomology_one
  have h₂ := subsingleton_cohomology_curveDirectImage hp hpr hs hc
    RiemannSphere.subsingleton_holomorphicCohomology_two
  exact ⟨moduleFirstEdge_injective hp _ h₁, moduleFirstEdge_surjective hp _ h₂⟩

end ComplexGeometry
