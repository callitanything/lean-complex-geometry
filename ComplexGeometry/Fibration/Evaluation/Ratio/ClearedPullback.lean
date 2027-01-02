module

import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedImage
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
import ComplexGeometry.Fibration.Evaluation.Floor.RemainderCriterion
import ComplexGeometry.Fibration.Evaluation.Floor.RemainderClass
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
public import ComplexGeometry.LineBundle.Canonical.Basic
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Picard.Pullback

/-!
# The cleared base line when all component ratios agree
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CurveDivisor

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u : L.sections}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  [T1Space B] {q : B → ℚ} (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
  (h : ∀ b, HasFiberRatioAt hp u b (q b))
  {ν : Type*} (A : LineCocycle ℂ B ν)
  (hK : (canonicalLine E M).picardClass = (A.pullback hp).picardClass * L.picardClass)
  [CompactSpace B]

include hK in
theorem canonical_power_eq_pullback_clearedLine
    (hv : ∀ b, HasProportionalFiberAt hp u b (q b)) :
    ((canonicalLine E M).power (commonDenominator (ratioDivisor ho hc hs h))).picardClass =
      ((clearedLine A (ratioDivisor ho hc hs h)).pullback hp).picardClass := by
  rw [canonical_power_picardClass_eq_pullback_mul_remainder ho hc hs h _ A hK]
  have hrem : (floorRemainderLine ho hc hs h (commonDenominator (ratioDivisor ho hc hs h))).IsTrivial :=
    ⟨floorRemainder ho hc hs h _, (floorRemainder_commonDenominator_iff ho hc hs h).mpr hv⟩
  rw [(picardClass_eq_one_iff _).mpr hrem, mul_one,
    floorDivisor_eq_roundedDivisor hp ho hs h _ hc]
  rfl

include hK in
theorem isTorsion_canonical_of_clearedLine
    (ht : (clearedLine A (ratioDivisor ho hc hs h)).IsTorsion)
    (hv : ∀ b, HasProportionalFiberAt hp u b (q b)) :
    (canonicalLine E M).IsTorsion := by
  obtain ⟨n, hn, ht⟩ := ht
  let N := commonDenominator (ratioDivisor ho hc hs h)
  refine ⟨N * n, Nat.mul_pos (commonDenominator_pos _) hn, ?_⟩
  apply (picardClass_eq_one_iff _).mp
  have he := canonical_power_eq_pullback_clearedLine ho hc hs h A hK hv
  have hh : ((canonicalLine E M).power N).picardClass ^ n = 1 := by
    rw [he, ← PicardGroup.pullback_picardClass hp, ← map_pow, ← zpow_natCast,
      ← picardClass_power, (picardClass_eq_one_iff _).mpr ht, map_one]
  rw [picardClass_power, zpow_natCast, pow_mul]
  simpa [picardClass_power, zpow_natCast] using hh

end ComplexGeometry.LineCocycle
