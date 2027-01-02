module

import ComplexGeometry.Surface.Elliptic.Betti.SphereEulerBetti
import ComplexGeometry.Surface.AlgebraicDimension.One.EllipticFactor
import ComplexGeometry.Surface.AlgebraicDimension.One.RelativeMinimality
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Curve.Topology.CurveBetti
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound

/-!
# First Betti number when the base has genus zero and the Euler characteristic vanishes
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open scoped RiemannSphere

open Module LineCocycle CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (hb : curveGenus B = 0)
  (ha : algebraicDimension E X ≤ 1)
  (hχ : structureEulerChar E X = 0)

include f hb ha hχ

/-- Replace the genus zero base by the sphere while keeping the total surface. -/
theorem firstBettiNumber_of_genus_zero_euler_zero (hm : IsRelativelyMinimal E p) :
    firstBettiNumber X = 1 := by
  obtain ⟨_,_,_⟩ := f.base_properties
  obtain ⟨e⟩ := (curveGenus_eq_zero_iff_sphere B).mp hb
  have hc (c : RiemannSphere) : IsConnected ((e ∘ p) ⁻¹' {c}) := by
    have h : (e ∘ p) ⁻¹' {c} = p ⁻¹' {e.symm c} := by
      ext x
      change e (p x) = c ↔ p x = e.symm c
      exact ⟨fun h ↦ by rw [← h,e.symm_apply_apply],fun h ↦ by rw [h,e.apply_symm_apply]⟩
    rw [h]
    exact f.connected _
  have fq := isEllipticFibration_of_algebraicDimension_le_one f.dimension ha
    (e.contMDiff.comp f.holomorphic) hc
  have hq := (f.isRelativelyMinimal_iff_of_algebraicDimension_le_one ha).mp hm
  exact fq.firstBettiNumber_of_sphere_euler_zero ha hχ (hq.isRelativelyMinimal _)

end ComplexGeometry.IsEllipticFibration
