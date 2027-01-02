module

import ComplexGeometry.Fibration.Evaluation.Floor.RemainderClass
public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDegree
public import ComplexGeometry.Curve.Divisor.DivisorDegree
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.Fibration.Evaluation.Floor.FloorRemainder
public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree
public import ComplexGeometry.LineBundle.Canonical.Basic
import ComplexGeometry.Curve.Sphere.LineBundle.Point
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Removing a degree-zero base term on the projective line
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open CurveDivisor LineCocycle
open scoped Classical

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {p : M → RiemannSphere} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  {q : RiemannSphere → ℚ} (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
  (h : ∀ b, HasFiberRatioAt hp u b (q b))
  {ν : Type*} (A : LineCocycle ℂ RiemannSphere ν)
  (hK : (canonicalLine E M).picardClass = (A.pullback hp).picardClass * L.picardClass)
  {d : ℤ} (hA : A.picardClass = hyperplane.picardClass ^ d)
  (hd : rationalDegree (ratioDivisor ho hc hs h) d = 0)

include hA hd

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem isTrivial_multiple_of_zero_degree :
    ((A.power (commonDenominator (ratioDivisor ho hc hs h))).tensor
      (line (floorDivisor ho hc hs h (commonDenominator (ratioDivisor ho hc hs h))))).IsTrivial := by
  let Q := ratioDivisor ho hc hs h
  let k := commonDenominator Q
  have hr : roundedDegree Q d k = 0 := by
    have hh := roundedDegree_commonDenominator Q d
    rw [hd, mul_zero] at hh
    exact_mod_cast hh
  have hf := roundedDegree_of_eq_floor Q d k (floorDivisor ho hc hs h k)
    (floorDivisor_eq_floor ho hc hs h k)
  have hz : (k : ℤ) * d + degree (floorDivisor ho hc hs h k) = 0 := by omega
  apply (picardClass_eq_one_iff _).mp
  rw [picardClass_tensor, picardClass_power, hA, divisor_picardClass, ← zpow_mul, ← zpow_add]
  have he : d * (k : ℤ) + degree (floorDivisor ho hc hs h k) = 0 := by simpa [mul_comm] using hz
  rw [he, zpow_zero]

include hK in
theorem canonical_power_eq_remainder_of_zero_degree :
    ((canonicalLine E M).power (commonDenominator (ratioDivisor ho hc hs h))).picardClass =
      (floorRemainderLine ho hc hs h (commonDenominator (ratioDivisor ho hc hs h))).picardClass := by
  exact canonical_power_picardClass_eq_remainder ho hc hs h _ A hK
    (isTrivial_multiple_of_zero_degree ho hc hs h A hA hd)

end ComplexGeometry.RiemannSphere
