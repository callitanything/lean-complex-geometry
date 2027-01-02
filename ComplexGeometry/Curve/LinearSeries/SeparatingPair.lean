module

import ComplexGeometry.Curve.LinearSeries.LargeDegree
public import ComplexGeometry.LineBundle.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Sections separating two points on a compact connected curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]

theorem exists_separating_sections_curve {b c : B} (h : b ≠ c) :
    ∃ (L : LineCocycle ℂ B B) (s t : L.sections),
      s.val b = 0 ∧ s.val c ≠ 0 ∧ t.val b ≠ 0 := by
  let L := (line (point b)).power (2 * (curveGenus B : ℤ) + 1)
  have hd : 2 * (curveGenus B : ℤ) + 1 ≤ L.degree := by
    unfold L
    rw [degree_power, (isPointSection b).degree_eq_one, mul_one]
  obtain ⟨s,hs,hc⟩ := L.separates_points_of_degree hd h
  obtain ⟨t,ht⟩ := L.surjective_evaluate_of_degree (by omega) b 1
  exact ⟨L,s,t,hs,hc,(show t.val b = 1 from ht).trans_ne one_ne_zero⟩

end ComplexGeometry
