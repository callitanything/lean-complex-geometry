module

public import ComplexGeometryHRR.DualLowChern
public import ComplexGeometryHRR.GlobalCharacterTwo
public import ComplexGeometryHRR.GlobalFirst
public import ANNS.ChapterIII.DualBundle

@[expose] public section

/-! The first three Chern-character components of the actual rank-two dual. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open scoped Bundle
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H 2) V)] (P : HolBundle.Presentation A V 2)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The zeroth character of the actual dual is its rank. -/
theorem dual_character_zero
    (hd : letI := modelTopology (H 2) (Dual.bundle P).V; ContinuousHermitianMetric (Dual.bundle P).V) :
    chernCharacterKZeroComponent X 0 (coefficient_class (Dual.bundle P).data) =
      (2 : ℚ) • singularCohomologyOne ℚ X := by
  let := modelTopology (H 2) (Dual.bundle P).V
  let := coefficient_finite (Dual.bundle P).data
  change chernCharacterKZeroComponent X 0 (ComplexBundle.kZeroClass (Dual.bundle P).V) = _
  rw [chernCharacterKZeroComponent_bundle _ hd]
  exact globalChernCharacterComponent_zero_of_finrank _ hd 2 (coefficient_rank (Dual.bundle P).data)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The degree-two character of the dual is minus the first Chern class. -/
theorem dual_character_one
    (h : letI := modelTopology (H 2) V; ContinuousHermitianMetric V)
    (hd : letI := modelTopology (H 2) (Dual.bundle P).V; ContinuousHermitianMetric (Dual.bundle P).V) :
    letI := modelTopology (H 2) V
    letI := coefficient_finite P
    chernCharacterKZeroComponent X 1 (coefficient_class (Dual.bundle P).data) = -rationalChern V h 1 := by
  let := modelTopology (H 2) V
  let := coefficient_finite P
  let := modelTopology (H 2) (Dual.bundle P).V
  let := coefficient_finite (Dual.bundle P).data
  change chernCharacterKZeroComponent X 1 (ComplexBundle.kZeroClass (Dual.bundle P).V) = _
  rw [chernCharacterKZeroComponent_bundle _ hd]
  exact (global_character_first _ hd 2 (coefficient_rank (Dual.bundle P).data)).trans
    (dual_rationalChern_one P h hd)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The degree-four character of the dual has the original rank-two Newton form. -/
theorem dual_character_two
    (h : letI := modelTopology (H 2) V; ContinuousHermitianMetric V)
    (hd : letI := modelTopology (H 2) (Dual.bundle P).V; ContinuousHermitianMetric (Dual.bundle P).V) :
    letI := modelTopology (H 2) V
    letI := coefficient_finite P
    chernCharacterKZeroComponent X 2 (coefficient_class (Dual.bundle P).data) = (1 / 2 : ℚ) •
      (singularCohomologyEvenCup ℚ X 1 1 (rationalChern V h 1) (rationalChern V h 1) -
        (2 : ℕ) • rationalChern V h 2) := by
  let := modelTopology (H 2) V
  let := coefficient_finite P
  let := modelTopology (H 2) (Dual.bundle P).V
  let := coefficient_finite (Dual.bundle P).data
  change chernCharacterKZeroComponent X 2 (ComplexBundle.kZeroClass (Dual.bundle P).V) = _
  rw [chernCharacterKZeroComponent_bundle _ hd,
    global_character_two _ hd (coefficient_rank (Dual.bundle P).data),
    dual_rationalChern_one P h hd, dual_rationalChern_two P h hd]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

end IndexInterop
