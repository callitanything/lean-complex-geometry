module

import ComplexGeometry.Fibration.Canonical.TrivialCanonicalImage
import ComplexGeometry.Fibration.Evaluation.Floor.RemainderCriterion
import ComplexGeometry.LineBundle.Section.Compact
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.Floor.FloorRemainder
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Picard.Basic
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedRatio

/-!
# Torsion of the canonical line forces proportional fiber data

One multiple can be taken divisible by both the canonical order and
every local denominator. The remaining section is then a nonzero
section of a trivial line on a compact connected manifold.
-/

public section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CurveDivisor

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u : L.sections}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  [T1Space B] {q : B → ℚ} (h : ∀ b, HasFiberRatioAt hp u b (q b))
  {ν : Type*} (A : LineCocycle ℂ B ν)
  (hK : (canonicalLine E M).picardClass = (A.pullback hp).picardClass * L.picardClass)
  [CompactSpace B] [ConnectedSpace M]

include ho hs hpr hconn h hK in
theorem proportional_of_isTorsion_canonical
    (ht : (canonicalLine E M).IsTorsion) :
    ∀ b, HasProportionalFiberAt hp u b (q b) := by
  classical
  let _ : CompactSpace M := ⟨by simpa using hpr.isCompact_preimage isCompact_univ⟩
  obtain ⟨n, hn, htriv⟩ := ht
  let N := commonDenominator (ratioDivisor ho hpr.isClosedMap hs h)
  let k := N * n
  have hk : 0 < k := Nat.mul_pos (commonDenominator_pos _) hn
  have hpow : ((canonicalLine E M).power k).IsTrivial := by
    apply ((canonicalLine E M).isTrivial_natPower_iff k).mpr
    have hh := ((canonicalLine E M).isTrivial_natPower_iff n).mp htriv
    exact dvd_trans hh ⟨N, by simp [k, mul_comm]⟩
  have hrem := (trivial_factors_of_trivial_canonical_power hp ho hs hpr hconn h A hK k hpow).2
  have htor : (floorRemainderLine ho hpr.isClosedMap hs h k).IsTorsion :=
    ⟨1, by norm_num, by simpa using hrem⟩
  have hzero : ∀ x, (floorRemainder ho hpr.isClosedMap hs h k).val x ≠ 0 :=
    htor.nowhere_zero (floorRemainder_ne_zero ho hpr.isClosedMap hs h k)
  have hden : ∀ b, (q b).den ∣ k := by
    have hh := (commonDenominator_dvd_iff (ratioDivisor ho hpr.isClosedMap hs h) k).mp
      (show N ∣ k from ⟨n, rfl⟩)
    simpa only [ratioDivisor_apply] using hh
  exact (floorRemainder_nowhere_zero_iff ho hpr.isClosedMap hs h k hk hden).mp hzero

end ComplexGeometry.LineCocycle
