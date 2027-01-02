module

import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedImage
import ComplexGeometry.Fibration.Evaluation.Rounding.SectionPeriod
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Fibration.Evaluation.Rounding.ZeroRoundingLoss

/-!
# Exact plurigenera over a compact curve when the cleared line is torsion

The order of the base line and the least common denominator multiply.
No componentwise proportionality hypothesis occurs here.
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
  [CompactSpace B] [ConnectedSpace B]
  (ht : (clearedLine A (ratioDivisor ho hpr.isClosedMap hs h)).IsTorsion)

include hconn hK ht

theorem plurigenus_of_torsion_clearedLine (k : ℕ) :
    plurigenus E M k =
      if commonDenominator (ratioDivisor ho hpr.isClosedMap hs h) *
        orderOf (clearedLine A (ratioDivisor ho hpr.isClosedMap hs h)).picardClass ∣ k then 1 else 0 := by
  rw [plurigenus_eq_finrank_roundedLine hp ho hs hpr hconn h A hK k]
  exact finrank_roundedLine_of_torsion A (ratioDivisor ho hpr.isClosedMap hs h) k ht

theorem exists_positive_plurigenus_of_torsion_clearedLine :
    ∃ k : ℕ, 0 < k ∧ plurigenus E M k = 1 := by
  let Q := ratioDivisor ho hpr.isClosedMap hs h
  let r := commonDenominator Q * orderOf (clearedLine A Q).picardClass
  have hr : 0 < r := by
    apply Nat.mul_pos (commonDenominator_pos Q)
    exact ((isTorsion_iff_isOfFinOrder _).mp ht).orderOf_pos
  refine ⟨r, hr, ?_⟩
  rw [plurigenus_of_torsion_clearedLine hp ho hs hpr hconn h A hK ht]
  simp [r, Q]

end ComplexGeometry.LineCocycle
