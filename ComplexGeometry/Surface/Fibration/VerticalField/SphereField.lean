module

import ComplexGeometry.Surface.Fibration.VerticalField.CriticalField
import ComplexGeometry.Curve.Sphere.LineBundle.ContinuousDual
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.Surface.Fibration.VerticalField.VerticalVector

/-!
# A critical point field over the Riemann sphere
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Bundle Module

open RiemannSphere
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] {p : X → RiemannSphere}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (U : (((hyperplane.power (-1)).homLine (canonicalLine ℂ RiemannSphere)).pullback hp).Hom
    (canonicalLine E X))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) [CompactSpace X] [T2Space X]

theorem exists_sphere_field_with_vertical_germs {b : RiemannSphere}
    (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hU : ∀ x, U.val x ≠ 0) :
    ∃ V : ∀ x : X, TangentSpace 𝓘(ℂ,E) x,
      (Continuous fun x ↦ TotalSpace.mk' E x (V x)) ∧
      (∀ x, V x = 0 ↔ modelDifferential E ℂ p x = 0) ∧
      ∀ y, modelDifferential E ℂ p y = 0 →
        ∃ (i : RiemannSphere) (c : X → ℂ), p y ∈ hyperplane.domain i ∧ U.val y ≠ 0 ∧ ContinuousAt c y ∧
          c y ≠ 0 ∧ ∀ᶠ z in 𝓝 y, (V z : E) = c z • verticalVector hp (hyperplane.power (-1)) U e i z := by
  obtain ⟨s,hs,hb⟩ := exists_continuous_dual_point b
  exact exists_field_with_vertical_germs hp (hyperplane.power (-1)) U e s hr hU hs
    fun x ↦ (hb x).mp

end ComplexGeometry
