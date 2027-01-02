module

public import ComplexGeometryHRR.SurfaceEvenUnit
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

/-! The low-degree cohomological product for a rank-two dual. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
variable (X : Type) [TopologicalSpace X]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
/-- The weight-two product is twice the Todd term minus the second Chern class. -/
theorem dual_weight_two_cohomology
    (a t : ∀ j, singularCohomology ℚ X (2 * j))
    (c : singularCohomology ℚ X 2) (d : singularCohomology ℚ X 4)
    (ha0 : a 0 = (2 : ℕ) • singularCohomologyOne ℚ X)
    (ha1 : a 1 = -c)
    (ha2 : (2 : ℕ) • a 2 = singularCohomologyEvenCup ℚ X 1 1 c c - (2 : ℕ) • d)
    (ht0 : t 0 = singularCohomologyOne ℚ X) (ht1 : (2 : ℕ) • t 1 = c) :
    (2 : ℕ) • cupSeries a t 2 = (4 : ℕ) • t 2 - (2 : ℕ) • d := by
  have hl : singularCohomologyEvenCup ℚ X 0 2 ((2 : ℕ) • singularCohomologyOne ℚ X) (t 2) =
      (2 : ℕ) • t 2 := by
    rw [map_nsmul]
    change (2 : ℕ) • (singularCohomologyEvenCup ℚ X 0 2 (singularCohomologyOne ℚ X) (t 2)) = _
    rw [evenCup_unit_left]
  have hm : singularCohomologyEvenCup ℚ X 1 1 (-c) (t 1) =
      - singularCohomologyEvenCup ℚ X 1 1 c (t 1) := by
    simp only [map_neg, LinearMap.neg_apply]
  rw [cupSeries_two, ha0, ha1, ht0, hl, hm, evenCup_unit_right]
  apply singularEvenCohomologyOf_injective ℚ X 2
  simp only [map_nsmul, map_sub, map_add, map_neg]
  rw [singularEvenCohomologyOf_cup ℚ X 1 1]
  have ht := congrArg (singularEvenCohomologyOf ℚ X 1) ht1
  have ha := congrArg (singularEvenCohomologyOf ℚ X 2) ha2
  simp only [map_nsmul, map_sub] at ht ha
  rw [singularEvenCohomologyOf_cup ℚ X 1 1] at ha
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at ht ha ⊢
  have hh := dual_weight_two_ring
    (singularEvenCohomologyOf ℚ X 1 (t 1)) (singularEvenCohomologyOf ℚ X 1 c)
    (singularEvenCohomologyOf ℚ X 2 (a 2)) (singularEvenCohomologyOf ℚ X 2 d)
    (singularEvenCohomologyOf ℚ X 2 (t 2)) ht ha
  simpa only [neg_mul] using hh

end IndexInterop
