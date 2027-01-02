module

public import ComplexGeometryHRR.RankTwoTwist
public import ANNS.ChapterIII.DualBundle

@[expose] public section

/-! Read the determinant relation of a rank-two dual twist in rational cohomology. -/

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

/-- Taking first characters only cancels two after rationalization. -/
theorem twist_line_eq_neg_first
    (h : letI := modelTopology (H 2) V; ContinuousHermitianMetric V)
    (ht : coefficient_class P * cocycleKClass K = coefficient_class (Dual.bundle P).data) :
    letI := modelTopology (H 2) V
    letI := coefficient_finite P
    singularCohomologyRationalization X 2 (indexChern K) = -rationalChern V h 1 := by
  let := modelTopology (H 2) V
  let := coefficient_finite P
  have hc := rank_two_twist_difference P K h
  rw [ht, sub_self, map_zero] at hc
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp hc.symm).resolve_left (by norm_num))

end IndexInterop
