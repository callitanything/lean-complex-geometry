module

public import ComplexGeometry.Curve.Chart.CurveParameter
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Manifold.Derivative.LocalInverse

/-!
# A centered parameter is a local biholomorphism throughout its chart
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

theorem isLocalDiffeomorphAt_curveParameter {B : Type*} [TopologicalSpace B]
    [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] {b x : B}
    (hx : x ∈ (chartAt ℂ b).source) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ∞ (curveParameter b) x := by
  let c : ℂ := chartAt ℂ b b
  let d : ℂ ≃ₘ[ℂ] ℂ :=
    { toEquiv := Equiv.addRight (-c)
      contMDiff_toFun := by
        convert (contDiff_id.sub contDiff_const : ContDiff ℂ ∞ (fun z : ℂ ↦ z - c)).contMDiff using 1
        funext z
        simp [sub_eq_add_neg]
      contMDiff_invFun := by
        convert (contDiff_id.add contDiff_const : ContDiff ℂ ∞ (fun z : ℂ ↦ z + c)).contMDiff using 1
        funext z
        simp }
  have he : curveParameter b = d ∘ (chartAt ℂ b) := by
    funext z
    change (chartAt ℂ b) z - c = (chartAt ℂ b) z + -c
    exact sub_eq_add_neg _ _
  rw [he]
  exact (isLocalDiffeomorphAt_chartAt hx).comp _ _ (d.isLocalDiffeomorph _)

end ComplexGeometry
