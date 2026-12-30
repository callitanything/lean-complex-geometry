module

public import ComplexGeometryHRR.MetricLocalBijective
public import AtiyahSinger.Topology.ModelBundleTopology
public import AtiyahSinger.Topology.BundleIso

@[expose] public section

/-! The metric dual is a continuous family of invertible maps in
an actual display, with inverse continuity obtained from the bundle API. -/
noncomputable section
namespace IndexInterop

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.OneOne ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe
open AtiyahSinger.ComplexBundle Bundle
open scoped Bundle

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} {b : A.Pure n} (g : Fundamental.Metric b)

/-- The forward metric dual in the display trivialization. -/
def displayMetricHom (a : P.Display) :
    letI := modelTopology (H a.dim) (Bundle.Trivial a.base (H a.dim))
    Hom (Bundle.Trivial a.base (H a.dim)) (Bundle.Trivial a.base (H a.dim)) := by
  letI := modelTopology (H a.dim) (Bundle.Trivial a.base (H a.dim))
  refine ⟨fun x ↦ metricDual ((a.baseMetric g).m (a.e x.val)), ?_⟩
  let e := (unitTotalHomeomorph (H a.dim) (Bundle.Trivial a.base (H a.dim))).trans
    (Bundle.Trivial.homeomorphProd a.base (H a.dim))
  have hc : Continuous (fun p : a.base × H a.dim ↦
      (p.1, metricDual ((a.baseMetric g).m (a.e p.1.val)) p.2)) :=
    continuous_fst.prodMk (display_metricDual_continuous g a)
  exact e.symm.continuous.comp (hc.comp e.continuous)

/-- Fiberwise positivity and finite rank give the continuous inverse. -/
def displayMetricIso (a : P.Display) :
    letI := modelTopology (H a.dim) (Bundle.Trivial a.base (H a.dim))
    Iso (Bundle.Trivial a.base (H a.dim)) (Bundle.Trivial a.base (H a.dim)) := by
  letI := modelTopology (H a.dim) (Bundle.Trivial a.base (H a.dim))
  letI := isFiniteRank_model (H a.dim) (Bundle.Trivial a.base (H a.dim))
  exact (displayMetricHom g a).toIso (display_metricDual_bijective g a)
