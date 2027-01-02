module

import ComplexGeometry.Curve.Point.Evaluation
import ComplexGeometry.Curve.Degree.NegativePower
public import ComplexGeometry.Curve.Point.Section
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Section.Compact

/-!
# Powers of a point line with a section avoiding that point

The increase in dimension is exactly one for each positive step.
The assumption on the second section is essential.
-/

public section

open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology Classical

namespace ComplexGeometry.LineCocycle

variable {B ι κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {L : LineCocycle ℂ B ι} {K : LineCocycle ℂ B κ}
  {s : L.sections} {b : B}
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {t : L.sections}

theorem IsPointSection.finrank_natPower (h : IsPointSection s b)
    (ht : t.val b ≠ 0) (n : ℕ) : finrank ℂ (L.power n).sections = n + 1 := by
  induction n with
  | zero =>
      have hh : (L.power 0).IsTrivial := ((L.power 0).isTrivial_iff_iso).mpr ⟨L.powerZeroIso.symm⟩
      simpa using hh.finrank_eq_one
  | succ n ih =>
      have hp : (L.powSection t (n + 1)).val b ≠ 0 := by
        simpa using pow_ne_zero (n + 1) ht
      have hh := h.finrank_eq_succ hp
      have hc : (L.homLine (L.power ((n + 1 : ℕ) : ℤ))).picardClass = (L.power n).picardClass := by
        rw [homLine, picardClass_tensor, picardClass_power, picardClass_power, picardClass_power, ← zpow_add]
        congr 1
        push_cast
        ring
      obtain ⟨e⟩ := (picardClass_eq_iff _ _).mp hc
      rw [e.finrank_eq, ih] at hh
      simpa [Nat.add_assoc] using hh

theorem IsPointSection.finrank_power (h : IsPointSection s b)
    (ht : t.val b ≠ 0) (n : ℤ) : finrank ℂ (L.power n).sections = (n + 1).toNat := by
  cases n with
  | ofNat n =>
      simpa using h.finrank_natPower ht n
  | negSucc n =>
      have hn : Int.negSucc n < 0 := by omega
      have hh := finrank_negative_power h.ne_zero h.at_point hn
      have hz : (Int.negSucc n + 1).toNat = 0 := Int.toNat_of_nonpos (by omega)
      simpa [hz] using hh

end ComplexGeometry.LineCocycle
