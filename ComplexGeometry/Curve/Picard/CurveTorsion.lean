module

import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedPullback
import ComplexGeometry.Fibration.Canonical.ProportionalOfTorsion
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
public import ComplexGeometry.LineBundle.Canonical.Basic
import ComplexGeometry.Fibration.Canonical.TrivialCanonicalImage
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedImage
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Torsion criterion for a vertical canonical presentation

It separates the base obstruction from equality of the component
ratios. The necessity on the base uses only the direct image formula.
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
  [CompactSpace B]

include hconn hK

theorem isTorsion_clearedLine_of_canonical (ht : (canonicalLine E M).IsTorsion) :
    (clearedLine A (ratioDivisor ho hpr.isClosedMap hs h)).IsTorsion := by
  classical
  obtain ⟨n, hn, ht⟩ := ht
  let N := commonDenominator (ratioDivisor ho hpr.isClosedMap hs h)
  let k := N * n
  have hpow : ((canonicalLine E M).power k).IsTrivial := by
    apply ((canonicalLine E M).isTrivial_natPower_iff k).mpr
    exact dvd_trans (((canonicalLine E M).isTrivial_natPower_iff n).mp ht)
      ⟨N, by simp [k, mul_comm]⟩
  have hb := (trivial_factors_of_trivial_canonical_power hp ho hs hpr hconn h A hK k hpow).1
  rw [floorDivisor_eq_roundedDivisor hp ho hs h k hpr.isClosedMap] at hb
  have hd : orderOf (clearedLine A (ratioDivisor ho hpr.isClosedMap hs h)).picardClass ∣ n := by
    apply (isTrivial_roundedLine_mul_iff A (ratioDivisor ho hpr.isClosedMap hs h) n).mp
    exact hb
  exact ⟨n, hn, ((clearedLine A (ratioDivisor ho hpr.isClosedMap hs h)).isTrivial_natPower_iff n).mpr hd⟩

theorem isTorsion_canonical_iff_clearedLine [ConnectedSpace M] :
    (canonicalLine E M).IsTorsion ↔
      (clearedLine A (ratioDivisor ho hpr.isClosedMap hs h)).IsTorsion ∧
        ∀ b, HasProportionalFiberAt hp u b (q b) := by
  constructor
  · intro ht
    exact ⟨isTorsion_clearedLine_of_canonical hp ho hs hpr hconn h A hK ht,
      proportional_of_isTorsion_canonical hp ho hs hpr hconn h A hK ht⟩
  · rintro ⟨ht, hv⟩
    exact isTorsion_canonical_of_clearedLine ho hpr.isClosedMap hs h A hK ht hv

end ComplexGeometry.LineCocycle
