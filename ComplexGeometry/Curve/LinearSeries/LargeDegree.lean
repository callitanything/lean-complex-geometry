module

import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
import ComplexGeometry.Curve.Germ.VanishingOrderMap
public import ComplexGeometry.Curve.Point.Evaluation
public import ComplexGeometry.Curve.RiemannRoch.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Linear series of large degree on a compact connected curve

Degree at least twice the genus gives generation by global sections.
Adding one to this bound separates distinct points and gives a simple
zero at any chosen point.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor
open scoped ENat

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B] {ι : Type*} (L : LineCocycle ℂ B ι)

/-- Evaluation in the preferred frame is onto at every point. -/
theorem surjective_evaluate_of_degree (hd : 2 * (curveGenus B : ℤ) ≤ L.degree) (b : B) :
    Surjective (L.evaluate b) := by
  let P := line (point b)
  let a := canonicalSection (point b) (point_nonneg b)
  have ha : IsPointSection a b := CurveDivisor.isPointSection b
  have hP : P.degree = 1 := ha.degree_eq_one
  have hL : 2 * (curveGenus B : ℤ) - 2 < L.degree := by omega
  have hH : 2 * (curveGenus B : ℤ) - 2 < (P.homLine L).degree := by
    rw [degree_homLine, hP]
    omega
  have h1 := L.finrank_of_degree_gt hL
  have h2 := (P.homLine L).finrank_of_degree_gt hH
  change (finrank ℂ (P.Hom L) : ℤ) = (P.homLine L).degree + 1 - curveGenus B at h2
  rw [degree_homLine, hP] at h2
  have hr := ha.finrank_eq_add L
  have hdim : finrank ℂ (LinearMap.range (L.evaluate b)) = 1 := by
    have hr' : (finrank ℂ L.sections : ℤ) =
        (finrank ℂ (P.Hom L) : ℤ) + finrank ℂ (LinearMap.range (L.evaluate b)) := by exact_mod_cast hr
    omega
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  simpa using hdim

/-- Impose the indicated zeros and realize the precise order at any one chosen point. -/
theorem exists_section_of_prescribed_order (D : Function.locallyFinsupp B ℤ) (hD : 0 ≤ D)
    (hd : 2 * (curveGenus B : ℤ) + CurveDivisor.degree D ≤ L.degree) (b : B) :
    ∃ s : L.sections, (∀ x, ((D x).toNat : ℕ∞) ≤ L.vanishingOrder s x) ∧
      L.vanishingOrder s b = ((D b).toNat : ℕ∞) := by
  let P := line D
  let a := canonicalSection D hD
  let H := P.homLine L
  have hdH : 2 * (curveGenus B : ℤ) ≤ H.degree := by
    change 2 * (curveGenus B : ℤ) ≤ (P.homLine L).degree
    rw [degree_homLine, degree_divisor]
    omega
  obtain ⟨t, ht⟩ := H.surjective_evaluate_of_degree hdH b 1
  have hne : t.val b ≠ 0 := by
    change t.val b = 1 at ht
    rw [ht]
    exact one_ne_zero
  let s := (show P.Hom L from t).mapSections a
  refine ⟨s, ?_, ?_⟩
  · intro x
    have hh := (show P.Hom L from t).vanishingOrder_le a x
    rw [vanishingOrder_canonicalSection] at hh
    exact hh
  · change L.vanishingOrder ((show P.Hom L from t).mapSections a) b = _
    rw [Hom.vanishingOrder_mapSections, (H.vanishingOrder_eq_zero t).mpr hne,
      zero_add, vanishingOrder_canonicalSection]

theorem separates_points_of_degree (hd : 2 * (curveGenus B : ℤ) + 1 ≤ L.degree)
    {x y : B} (hne : x ≠ y) :
    ∃ s : L.sections, s.val x = 0 ∧ s.val y ≠ 0 := by
  classical
  have hp : 2 * (curveGenus B : ℤ) + CurveDivisor.degree (point x) ≤ L.degree := by
    rw [degree_point]
    omega
  obtain ⟨s, hs, hy⟩ := L.exists_section_of_prescribed_order (point x) (point_nonneg x) hp y
  refine ⟨s, ?_, ?_⟩
  · by_contra hx
    have hz := (L.vanishingOrder_eq_zero s).mpr hx
    have hl := hs x
    simp [point, Function.locallyFinsuppWithin.single_apply, hz] at hl
  · apply (L.vanishingOrder_eq_zero s).mp
    simpa [point, Function.locallyFinsuppWithin.single_apply, Ne.symm hne] using hy

theorem exists_simple_zero_of_degree (hd : 2 * (curveGenus B : ℤ) + 1 ≤ L.degree)
    (x : B) : ∃ s : L.sections, L.vanishingOrder s x = 1 := by
  classical
  have hp : 2 * (curveGenus B : ℤ) + CurveDivisor.degree (point x) ≤ L.degree := by
    rw [degree_point]
    omega
  obtain ⟨s, _, hs⟩ := L.exists_section_of_prescribed_order (point x) (point_nonneg x) hp x
  refine ⟨s, ?_⟩
  simpa [point, Function.locallyFinsuppWithin.single_apply] using hs

end ComplexGeometry.LineCocycle
