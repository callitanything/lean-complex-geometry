module

public import ComplexGeometry.Curve.Canonical.CurvePlurigenus
public import ComplexGeometry.Curve.Picard.CurveTorsion
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Order
public import ComplexGeometry.LineBundle.Picard.Order
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedImage
import ComplexGeometry.LineBundle.Picard.Pullback
import ComplexGeometry.Fibration.Evaluation.Rounding.ZeroRoundingLoss

/-!
# Canonical order over a compact curve

The convention for a nontorsion Picard class is order zero.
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

include hconn hK

theorem canonicalOrder_of_torsion_vertical
    (ht : (canonicalLine E M).IsTorsion) :
    canonicalOrder E M =
      commonDenominator (ratioDivisor ho hpr.isClosedMap hs h) *
        orderOf (clearedLine A (ratioDivisor ho hpr.isClosedMap hs h)).picardClass := by
  classical
  let _ : CompactSpace M := ⟨by simpa using hpr.isCompact_preimage isCompact_univ⟩
  let _ : ConnectedSpace B := hs.connectedSpace hp.continuous
  have hbase := isTorsion_clearedLine_of_canonical hp ho hs hpr hconn h A hK ht
  have hpos : 0 < canonicalOrder E M := (isTorsion_canonicalLine_iff E M).mp ht
  have hper (n : ℕ) : (canonicalOrder E M ∣ n) ↔
      commonDenominator (ratioDivisor ho hpr.isClosedMap hs h) *
        orderOf (clearedLine A (ratioDivisor ho hpr.isClosedMap hs h)).picardClass ∣ n := by
    have hf := finrank_canonicalPower_of_order E M hpos (n : ℤ)
    have hp' := plurigenus_of_torsion_clearedLine hp ho hs hpr hconn h A hK hbase n
    change plurigenus E M n = _ at hf
    simp only [Int.natCast_dvd_natCast] at hf
    rw [hp'] at hf
    split at hf <;> split at hf <;> simp_all
  exact Nat.dvd_antisymm ((hper _).mpr dvd_rfl) ((hper _).mp dvd_rfl)

open scoped Classical in
theorem canonicalOrder_eq_ite_of_vertical :
    canonicalOrder E M =
      if ∀ b, HasProportionalFiberAt hp u b (q b) then
        commonDenominator (ratioDivisor ho hpr.isClosedMap hs h) *
          orderOf (clearedLine A (ratioDivisor ho hpr.isClosedMap hs h)).picardClass
      else 0 := by
  let _ : CompactSpace M := ⟨by simpa using hpr.isCompact_preimage isCompact_univ⟩
  by_cases ht : (canonicalLine E M).IsTorsion
  · have hv := ((isTorsion_canonical_iff_clearedLine hp ho hs hpr hconn h A hK).mp ht).2
    split_ifs
    exact canonicalOrder_of_torsion_vertical hp ho hs hpr hconn h A hK ht
  · have hz : canonicalOrder E M = 0 := Nat.eq_zero_of_not_pos
      (fun hp' ↦ ht ((isTorsion_canonicalLine_iff E M).mpr hp'))
    rw [hz]
    split_ifs with hv
    · have hb : ¬ (clearedLine A (ratioDivisor ho hpr.isClosedMap hs h)).IsTorsion :=
        fun hb ↦ ht ((isTorsion_canonical_iff_clearedLine hp ho hs hpr hconn h A hK).mpr ⟨hb, hv⟩)
      have ho' : orderOf (clearedLine A (ratioDivisor ho hpr.isClosedMap hs h)).picardClass = 0 :=
        orderOf_eq_zero_iff.mpr (fun hh ↦ hb ((isTorsion_iff_isOfFinOrder _).mpr hh))
      simp [ho']
    · rfl

end ComplexGeometry.LineCocycle
