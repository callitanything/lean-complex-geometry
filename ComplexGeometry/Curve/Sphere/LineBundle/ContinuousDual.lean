module

import ComplexGeometry.LineBundle.Continuous.DualCoefficient
import ComplexGeometry.Curve.Sphere.LineBundle.Point
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.LineBundle.Section.Operations

/-!
# A continuous dual section with one prescribed zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open LineCocycle

open scoped RiemannSphere

theorem exists_continuous_dual_point (b : RiemannSphere) :
    ∃ s : RiemannSphere → ℂ,
      (∀ i, ContinuousOn ((hyperplane.power (-1)).coeff s i) (hyperplane.domain i)) ∧
      ∀ x, s x = 0 ↔ x = b := by
  obtain ⟨c,hc⟩ := exists_ne b
  refine ⟨continuousDual (pointSection b) (pointSection c),?_,?_⟩
  · intro i x hx
    refine (continuousAt_coeff_continuousDual _ _ hx ?_).continuousWithinAt
    rw [pointSection_ne_zero_iff,pointSection_ne_zero_iff]
    exact or_iff_not_imp_left.mpr fun h ↦ (not_not.mp h) ▸ hc.symm
  · intro x
    simpa only [ne_eq,not_not] using not_congr
      ((continuousDual_ne_zero_iff (pointSection b) (pointSection c) x).trans
        (pointSection_ne_zero_iff b x))

end ComplexGeometry.RiemannSphere
