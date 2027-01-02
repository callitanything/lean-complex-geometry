module

public import ComplexGeometryHRR.MetricExteriorParity
public import ComplexGeometryHRR.TangentHermitian
public import AtiyahSinger.Topology.ExteriorFamilyContinuity
public import ANNS.ChapterIII.FrameBaseMetric

@[expose] public section

/-! The forward metric dual varies continuously in an actual display.
No continuous choice of normal frame is used. -/
noncomputable section
namespace IndexInterop

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.OneOne ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe
open ComplexGeometry.DolCoordinates Matrix
open scoped ContDiff Topology Matrix

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} {b : A.Pure n} (g : Fundamental.Metric b)

theorem display_metric_continuous (a : P.Display) :
    Continuous (fun x : a.base ↦ (a.baseMetric g).m (a.e x.val)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply continuous_iff_continuousAt.mpr
  intro x
  have hz : a.e x.val ∈ a.domain := a.to_domain x.property
  have hs := ((a.baseMetric g).smooth (a.e x.val) hz i j).continuousAt
  have hc := a.e.continuousOn.continuousAt (a.e.open_source.mem_nhds (a.source x.property))
  exact (hs.comp hc).comp continuous_subtypeVal.continuousAt

theorem display_metricDual_continuous (a : P.Display) :
    Continuous (fun p : a.base × H a.dim ↦ metricDual ((a.baseMetric g).m (a.e p.1.val)) p.2) := by
  apply continuous_pi
  intro i
  change Continuous (fun p : a.base × H a.dim ↦
    ∑ j : Fin a.dim, p.2 j * (a.baseMetric g).m (a.e p.1.val) j i)
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp continuous_snd).mul
    ((continuous_apply i).comp ((continuous_apply j).comp ((display_metric_continuous g a).comp continuous_fst)))
