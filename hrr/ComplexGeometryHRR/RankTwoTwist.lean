module

public import ComplexGeometryHRR.GlobalFirst
public import ComplexGeometryHRR.CocycleTwistCharacter
public import ComplexGeometryHRR.DualLowChern
public import ANNS.ChapterIII.DualBundle

@[expose] public section

/-! Difference of the first characters of a rank-two twist and the dual. -/

noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open scoped Bundle

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H 2) V)] (P : HolBundle.Presentation A V 2)
  {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] (K : LineCocycle E X ι)

theorem rank_two_twist_difference
    (h : letI := modelTopology (H 2) V; ContinuousHermitianMetric V) :
    letI := modelTopology (H 2) V
    letI := coefficient_finite P
    let k : singularCohomology ℚ X (2 * 1) := singularCohomologyRationalization X 2 (indexChern K)
    chernCharacterKZeroComponent X 1
      (coefficient_class P * cocycleKClass K - coefficient_class (Dual.bundle P).data) =
        (2 : ℚ) • (k + rationalChern V h 1) := by
  let := modelTopology (H 2) V
  let := coefficient_finite P
  let D := (Dual.bundle P).V
  let := modelTopology (H 2) D
  let := coefficient_finite (Dual.bundle P).data
  let hd := (nonempty_continuousHermitianMetric D).some
  let k : singularCohomology ℚ X (2 * 1) := singularCohomologyRationalization X 2 (indexChern K)
  have hd' : chernCharacterKZeroComponent X 1 (coefficient_class (Dual.bundle P).data) =
      -rationalChern V h 1 :=
    (chernCharacterKZeroComponent_bundle D hd 1).trans
      ((global_character_first D hd 2 (coefficient_rank (Dual.bundle P).data)).trans
        (dual_rationalChern_one P h hd))
  have ht : chernCharacterKZeroComponent X 1 (coefficient_class P * cocycleKClass K) =
      ((2 : ℕ) : ℚ) • k + rationalChern V h 1 :=
    (cocycle_twist_character K V h 2 (coefficient_rank P)).trans
      (congrArg (((2 : ℕ) : ℚ) • k + ·) (global_character_first V h 2 (coefficient_rank P)))
  change _ = (2 : ℚ) • (k + rationalChern V h 1)
  rw [map_sub, ht, hd', Nat.cast_ofNat, sub_neg_eq_add, add_assoc, smul_add,
    two_smul ℚ (rationalChern V h 1)]

end IndexInterop
