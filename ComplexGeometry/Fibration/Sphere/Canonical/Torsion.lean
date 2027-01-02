module

import ComplexGeometry.Fibration.Sphere.Canonical.Remainder
import ComplexGeometry.LineBundle.Section.Compact
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.Fibration.Evaluation.Floor.FloorRemainder
public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Picard.Basic
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Torsion and the remaining section over the projective line

The comparison uses the actual section of the Hom line. No
connectivity hypothesis on regular fibers is needed here.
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

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

include hK hA hd

omit [T2Space M] in
theorem isTorsion_canonical_iff_remainder_nowhere_zero :
    (canonicalLine E M).IsTorsion ↔ ∀ x, (floorRemainder ho hc hs h (commonDenominator (ratioDivisor ho hc hs h))).val x ≠ 0 := by
  have he := canonical_power_eq_remainder_of_zero_degree ho hc hs h A hK hA hd
  constructor
  · intro ht
    have hr : (floorRemainderLine ho hc hs h (commonDenominator (ratioDivisor ho hc hs h))).IsTorsion := by
      rw [isTorsion_iff_isOfFinOrder, ← he, picardClass_power, zpow_natCast]
      exact ((isTorsion_iff_isOfFinOrder _).mp ht).pow
    exact hr.nowhere_zero (floorRemainder_ne_zero ho hc hs h _)
  · intro hn
    have hr : (floorRemainderLine ho hc hs h (commonDenominator (ratioDivisor ho hc hs h))).IsTrivial :=
      ⟨floorRemainder ho hc hs h _, hn⟩
    have hk : ((canonicalLine E M).power (commonDenominator (ratioDivisor ho hc hs h))).IsTrivial := by
      apply (picardClass_eq_one_iff _).mp
      rw [he]
      exact (picardClass_eq_one_iff _).mpr hr
    exact ⟨_, commonDenominator_pos _, hk⟩

omit [T2Space M] in
theorem isTorsion_canonical_iff_trivial_multiple :
    (canonicalLine E M).IsTorsion ↔
      ((canonicalLine E M).power (commonDenominator (ratioDivisor ho hc hs h))).IsTrivial := by
  constructor
  · intro ht
    have hn := (isTorsion_canonical_iff_remainder_nowhere_zero ho hc hs h A hK hA hd).mp ht
    apply (picardClass_eq_one_iff _).mp
    rw [canonical_power_eq_remainder_of_zero_degree ho hc hs h A hK hA hd]
    apply (picardClass_eq_one_iff _).mpr
    exact ⟨floorRemainder ho hc hs h _, hn⟩
  · intro ht
    exact ⟨_, commonDenominator_pos _, ht⟩

end ComplexGeometry.RiemannSphere
