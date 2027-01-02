module

import ComplexGeometry.Surface.Blowup.Numerical.RiemannRoch
public import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference
public import ComplexGeometry.Surface.Exceptional.ExceptionalMultiplicity
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Surface.Blowup.Numerical.Intersection
import ComplexGeometry.Surface.Exceptional.ExceptionalEuler

/-!
# Integral exceptional twists of lines on a point blowup
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  {ι κ : Type*} (L : LineCocycle E X ι) (P : LineCocycle E X κ)

/-- Pull back a line and subtract an arbitrary integral multiple of the
exceptional curve. For a nonnegative coefficient this is `transformLine`. -/
abbrev signedTransform (m : ℤ) :=
  ((exceptionalLine e a).power m).homLine (L.pullback (contMDiff_blowdown e a))

omit [CompactSpace X] in
theorem signedTransform_natCast (n : ℕ) :
    signedTransform e a L n = transformLine e a L n := rfl

theorem intersectionNumber_signedTransform (m n : ℤ) :
    (signedTransform e a L m).intersectionNumber (finrank_eq_two e)
      (signedTransform e a P n) = L.intersectionNumber (finrank_eq_two e) P - m * n := by
  simp only [signedTransform, intersectionNumber_homLine_left, intersectionNumber_homLine_right,
    intersectionNumber_power_left, intersectionNumber_power_right, intersectionNumber_pullback,
    intersectionNumber_pullback_exceptional, intersectionNumber_exceptional_pullback,
    intersectionNumber_exceptional_self]
  ring

theorem riemannRochDifference_signedTransform (m : ℤ) :
    (signedTransform e a L m).riemannRochDifference (finrank_eq_two e) =
      L.riemannRochDifference (finrank_eq_two e) := by
  unfold signedTransform
  rw [riemannRochDifference_homLine, riemannRochDifference_pullback]
  rw [picardClass_power]
  exact Subgroup.zpow_mem _ (exceptionalLine_mem_riemannRochSubgroup e a) m

end ComplexGeometry.PointBlowup
