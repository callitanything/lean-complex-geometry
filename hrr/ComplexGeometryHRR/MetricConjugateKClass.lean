module

public import ComplexGeometryHRR.MetricConjugateDual
public import ANNS.ChapterIII.DualBundle

@[expose] public section

/-! The actual holomorphic dual and the conjugate bundle have the same K class. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open scoped Bundle
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {A : Atlas X} {r : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H r) V)] (P : HolBundle.Presentation A V r)

/-- The dual coefficient class is represented by the conjugate original bundle. -/
theorem dual_coefficient_eq_conjugate
    (h : letI := modelTopology (H r) V; ContinuousHermitianMetric V) :
    letI := modelTopology (H r) V
    letI := coefficient_finite P
    coefficient_class (Dual.bundle P).data = ComplexBundle.kZeroClass (fun x ↦ Bar (V x)) := by
  let := modelTopology (H r) V
  let := coefficient_finite P
  let := modelTopology (H r) (Dual.bundle P).V
  let := coefficient_finite (Dual.bundle P).data
  exact (kZeroClass_eq_of_iso (conjugateMetricBundleIso P h)).symm

end IndexInterop
