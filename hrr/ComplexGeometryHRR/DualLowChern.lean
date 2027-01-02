module

public import ComplexGeometryHRR.ConjugateLowChern
public import ANNS.ChapterIII.DualBundle

@[expose] public section

/-! Low rational Chern classes of the actual holomorphic dual bundle. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open scoped Bundle
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {A : Atlas X} {r : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H r) V)] (P : HolBundle.Presentation A V r)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual dual's first rational Chern class is the negative of the original. -/
theorem dual_rationalChern_one
    (h : letI := modelTopology (H r) V; ContinuousHermitianMetric V)
    (hd : letI := modelTopology (H r) (Dual.bundle P).V; ContinuousHermitianMetric (Dual.bundle P).V) :
    letI := modelTopology (H r) V
    letI := coefficient_finite P
    letI := modelTopology (H r) (Dual.bundle P).V
    letI := coefficient_finite (Dual.bundle P).data
    rationalChern (Dual.bundle P).V hd 1 = -rationalChern V h 1 := by
  let := modelTopology (H r) V
  let := coefficient_finite P
  let := modelTopology (H r) (Dual.bundle P).V
  let := coefficient_finite (Dual.bundle P).data
  let hb := (nonempty_continuousHermitianMetric (fun x ↦ Bar (V x))).some
  have hc := globalChernClass_eq_of_iso (fun x ↦ Bar (V x)) hb (Dual.bundle P).V hd
    (conjugateMetricBundleIso P h) 1
  have hq := congrArg (singularCohomologyRationalization X 2) hc
  exact hq.symm.trans (conjugate_rationalChern_one V h hb r (coefficient_rank P))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual dual's second rational Chern class is unchanged. -/
theorem dual_rationalChern_two
    (h : letI := modelTopology (H r) V; ContinuousHermitianMetric V)
    (hd : letI := modelTopology (H r) (Dual.bundle P).V; ContinuousHermitianMetric (Dual.bundle P).V) :
    letI := modelTopology (H r) V
    letI := coefficient_finite P
    letI := modelTopology (H r) (Dual.bundle P).V
    letI := coefficient_finite (Dual.bundle P).data
    rationalChern (Dual.bundle P).V hd 2 = rationalChern V h 2 := by
  let := modelTopology (H r) V
  let := coefficient_finite P
  let := modelTopology (H r) (Dual.bundle P).V
  let := coefficient_finite (Dual.bundle P).data
  let hb := (nonempty_continuousHermitianMetric (fun x ↦ Bar (V x))).some
  have hc := globalChernClass_eq_of_iso (fun x ↦ Bar (V x)) hb (Dual.bundle P).V hd
    (conjugateMetricBundleIso P h) 2
  have hq := congrArg (singularCohomologyRationalization X 4) hc
  exact hq.symm.trans (conjugate_rationalChern_two V h hb r (coefficient_rank P))

end IndexInterop
