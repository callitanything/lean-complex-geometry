module

public import ComplexGeometry.Fibration.Evaluation.Floor.FloorRemainder
import ComplexGeometry.Fibration.VerticalDivisor.VerticalPlurigenus
import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Picard.Basic
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorPullbackFrame

/-!
# Factorization of the canonical class through the remaining line
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  [T1Space B] {q : B → ℚ} (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
  (h : ∀ b, HasFiberRatioAt hp u b (q b)) (k : ℕ)
  {ν : Type*} (A : LineCocycle ℂ B ν)
  (hK : (canonicalLine E M).picardClass = (A.pullback hp).picardClass * L.picardClass)

include hK

omit [T1Space B] in
theorem canonical_power_picardClass_eq_pullback_mul_remainder :
    ((canonicalLine E M).power k).picardClass =
      (((A.power k).tensor (CurveDivisor.line (floorDivisor ho hc hs h k))).pullback hp).picardClass *
        (floorRemainderLine ho hc hs h k).picardClass := by
  rw [canonical_power_picardClass_of_vertical hp A hK k]
  change (((A.power k).pullback hp).tensor (L.power k)).picardClass =
    (((A.power k).pullback hp).tensor
      ((CurveDivisor.line (floorDivisor ho hc hs h k)).pullback hp)).picardClass * _
  simp [floorRemainderLine, homLine, picardClass_tensor, picardClass_power]

omit [T1Space B] in
theorem canonical_power_picardClass_eq_remainder
    (hA : ((A.power k).tensor (CurveDivisor.line (floorDivisor ho hc hs h k))).IsTrivial) :
    ((canonicalLine E M).power k).picardClass = (floorRemainderLine ho hc hs h k).picardClass := by
  rw [canonical_power_picardClass_eq_pullback_mul_remainder ho hc hs h k A hK]
  have hh : ((A.power k).tensor (CurveDivisor.line (floorDivisor ho hc hs h k))).picardClass = 1 :=
    picardClass_eq_one_iff _ |>.mpr hA
  rw [← PicardGroup.pullback_picardClass hp, hh, map_one, one_mul]

end ComplexGeometry.LineCocycle
