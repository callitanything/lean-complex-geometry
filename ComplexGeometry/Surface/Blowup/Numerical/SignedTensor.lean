module

public import ComplexGeometry.Surface.Blowup.Numerical.SignedTransform
public import ComplexGeometry.LineBundle.Picard.Pullback
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Surface.Blowup.DirectImage.Cohomology
import ComplexGeometry.Surface.Blowup.Numerical.Intersection
import ComplexGeometry.Surface.Blowup.Numerical.RiemannRoch

/-!
# Tensor products and the Euler characteristic of signed transforms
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

omit [CompactSpace X] in
theorem picardClass_signedTransform (m : ℤ) :
    (signedTransform e a L m).picardClass =
      ((exceptionalLine e a).picardClass ^ m)⁻¹ *
        PicardGroup.pullback (contMDiff_blowdown e a) L.picardClass := by
  rw [signedTransform, homLine, picardClass_tensor, picardClass_dual, picardClass_power,
    PicardGroup.pullback_picardClass]

omit [CompactSpace X] in
theorem signedTransform_tensor (m n : ℤ) :
    Nonempty (((signedTransform e a L m).tensor (signedTransform e a P n)).Iso
      (signedTransform e a (L.tensor P) (m+n))) := by
  apply (picardClass_eq_iff _ _).mp
  rw [picardClass_tensor, picardClass_signedTransform, picardClass_signedTransform,
    picardClass_signedTransform, picardClass_tensor, map_mul, zpow_add, mul_inv_rev]
  ac_rfl

theorem holomorphicEulerChar_signedTransform (m : ℤ) :
    2 * (signedTransform e a L m).holomorphicEulerChar =
      2 * L.holomorphicEulerChar - m * (m+1) := by
  have h := riemannRochDifference_signedTransform e a L m
  rw [riemannRochDifference, riemannRochDifference, intersectionNumber_signedTransform,
    structureEulerChar_eq] at h
  rw [signedTransform, intersectionNumber_homLine_right, intersectionNumber_power_right,
    intersectionNumber_canonical_pullback, intersectionNumber_canonical_exceptional] at h
  unfold signedTransform
  linarith only [h]

end ComplexGeometry.PointBlowup
