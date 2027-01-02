module

import ComplexGeometry.Curve.Divisor.Section.RootCriterion
public import ComplexGeometry.Curve.Divisor.DivisorLine
public import ComplexGeometry.Curve.Divisor.ZeroDivisor
public import ComplexGeometry.LineBundle.Morphism.Divisibility
public import ComplexGeometry.LineBundle.Picard.Basic
import ComplexGeometry.Curve.Divisor.ZeroDivisorComparison
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Curve.Divisor.DivisorClass
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations

/-!
# A section cutting out one reduced point on a smooth curve

The numerical test is independent of the chosen local frame.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology Classical

namespace ComplexGeometry.LineCocycle

variable {B ι κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {L : LineCocycle ℂ B ι} {K : LineCocycle ℂ B κ}
  {s : L.sections} {b : B}

/-- A single simple zero and no other zeros. -/
structure IsPointSection (s : L.sections) (b : B) : Prop where
  simple : L.vanishingOrder s b = 1
  away : ∀ x, x ≠ b → s.val x ≠ 0

theorem IsPointSection.at_point (h : IsPointSection s b) : s.val b = 0 := by
  by_contra hn
  have hh := (L.vanishingOrder_eq_zero s).mpr hn
  rw [h.simple] at hh
  exact one_ne_zero hh

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem IsPointSection.ne_zero (h : IsPointSection s b) : s ≠ 0 := by
  intro hs
  have hh : L.vanishingOrder s b = ⊤ := (L.vanishingOrder_eq_top s).mpr (by
    filter_upwards [] with z
    exact congrFun (congrArg Subtype.val hs) z)
  rw [h.simple] at hh
  exact (by simp at hh)

variable [ConnectedSpace B]

theorem IsPointSection.zeroDivisor_eq (h : IsPointSection s b) :
    L.zeroDivisor s h.ne_zero = Function.locallyFinsuppWithin.single b (1 : ℤ) := by
  ext x
  by_cases hx : x = b
  · subst x
    simp [zeroDivisor_apply, h.simple]
  · have hz := (L.vanishingOrder_eq_zero s).mpr (h.away x hx)
    simp [zeroDivisor_apply, hz, hx]

theorem IsPointSection.dividesSection_iff (h : IsPointSection s b) (t : K.sections) :
    DividesSection s t ↔ t.val b = 0 := by
  rw [dividesSection_iff_vanishingOrder_le (L.dense_nonzero h.ne_zero)]
  constructor
  · intro hh
    have hn : K.vanishingOrder t b ≠ 0 := by
      have ho := hh b
      rw [h.simple] at ho
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one ho)
    exact not_not.mp (fun hz ↦ hn ((K.vanishingOrder_eq_zero t).mpr hz))
  · intro ht x
    by_cases hx : x = b
    · subst x
      rw [h.simple]
      apply Order.one_le_iff_ne_zero.mpr
      intro hz
      exact (K.vanishingOrder_eq_zero t).mp hz ht
    · rw [(L.vanishingOrder_eq_zero s).mpr (h.away x hx)]
      exact zero_le

/-- A point section identifies the Picard class of its line with that of the point divisor. -/
theorem IsPointSection.picardClass_eq (h : IsPointSection s b) :
    (CurveDivisor.line (Function.locallyFinsuppWithin.single b (1 : ℤ))).picardClass =
      L.picardClass := by
  obtain ⟨e, he⟩ := exists_iso_zeroDivisor h.ne_zero
  simpa only [h.zeroDivisor_eq] using e.picardClass_eq

end ComplexGeometry.LineCocycle
