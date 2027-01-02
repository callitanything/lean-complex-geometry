module

import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedImage
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Floor.FloorRemainder
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Picard.Pullback
import ComplexGeometry.LineBundle.Tensor.Evaluation
import ComplexGeometry.LineBundle.Tensor.Local
import ComplexGeometry.LineBundle.Tensor.Power
import ComplexGeometry.Curve.Divisor.DivisorClass
import ComplexGeometry.Fibration.Evaluation.Floor.RemainderClass

/-!
# The remaining line for any line with a line as direct image

The isomorphism with the direct image determines the evaluation
section. Its zero divisor gives the difference between the power
upstairs and the pullback of the rounded line.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory CurveDivisor

variable {E ι κ : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T1Space B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} {A : LineCocycle ℂ B κ}
  (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf)
  {Q : Function.locallyFinsupp B ℚ} (h : ∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b))

omit [T1Space B] in
theorem power_picardClass_eq_pullback_mul_remainder (k : ℕ) :
    (L.power k).picardClass =
      ((roundedLine A Q k).pullback hp).picardClass *
        (floorRemainderLine ho hc hs h k).picardClass := by
  have hQ : ratioDivisor ho hc hs h = Q := by
    ext b
    exact ratioDivisor_apply ho hc hs h b
  have hf : floorDivisor ho hc hs h k = roundedDivisor Q k := by
    rw [floorDivisor_eq_roundedDivisor hp ho hs h k hc, hQ]
  have hL : (L.power k).picardClass =
      (((A.pullback hp).power k).tensor (((A.pullback hp).homLine L).power k)).picardClass :=
    (((A.pullback hp).tensorHomIso L).ofTensorPower k).picardClass_eq.symm
  rw [hL]
  simp [roundedLine, floorRemainderLine, hf, homLine, pullback_tensor, pullback_power,
    picardClass_tensor, picardClass_power]

omit [T1Space B] in
theorem power_picardClass_eq_remainder [CompactSpace B]
    (ht : (clearedLine A Q).IsTrivial) :
    (L.power (commonDenominator Q)).picardClass =
      (floorRemainderLine ho hc hs h (commonDenominator Q)).picardClass := by
  rw [power_picardClass_eq_pullback_mul_remainder hp ho hc hs φ h]
  have hh : (clearedLine A Q).picardClass = 1 := (picardClass_eq_one_iff _).mpr ht
  change ((clearedLine A Q).pullback hp).picardClass * _ = _
  rw [← PicardGroup.pullback_picardClass hp, hh, map_one, one_mul]

end ComplexGeometry.LineCocycle
