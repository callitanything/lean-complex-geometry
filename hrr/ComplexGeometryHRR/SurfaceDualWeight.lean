module

public import ComplexGeometryHRR.SurfaceDualCup
public import ANNS.ChapterIII.DualBundle

@[expose] public section

/-! The original rank-two dual's Chern character times the original Todd class. -/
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
/-- Twice the weight-two product has no first-Chern-square contribution. -/
theorem dual_characteristic_weight_two
    (h : letI := modelTopology (H 2) V; ContinuousHermitianMetric V)
    (hd : letI := modelTopology (H 2) (Dual.bundle P).V; ContinuousHermitianMetric (Dual.bundle P).V) :
    letI := modelTopology (H 2) V
    letI := coefficient_finite P
    (2 : ℕ) • cupSeries (fun j ↦ chernCharacterKZeroComponent X j (coefficient_class (Dual.bundle P).data))
      (toddClassComponent V h) 2 =
      (4 : ℕ) • toddClassComponent V h 2 - (2 : ℕ) • rationalChern V h 2 := by
  let := modelTopology (H 2) V
  let := coefficient_finite P
  apply dual_weight_two_cohomology X
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact dual_character_zero P hd
  · exact dual_character_one P h hd
  · rw [dual_character_two P h hd]
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    norm_num
  · exact toddClassComponent_zero V h
  · exact two_smul_todd_one V h

end IndexInterop
