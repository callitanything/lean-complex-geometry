module

public import ComplexGeometryHRR.MetricTangentCoordinates
public import AtiyahSinger.Topology.ModelBundleTopology
public import ComplexGeometry.Analysis.Dolbeault.FixedDisplay

@[expose] public section

/-! The metric dual as a continuous map on the restricted actual tangent bundle. -/
noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open scoped Bundle Manifold Topology
attribute [local instance] holTangentNorm holTangentNormedSpace

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (b : A.Pure n) (g : Fundamental.Metric b)

local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

def displayTangentMetricHom (i : X) :
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    let U := (fixedDisplay b P i).base
    let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
    letI := modelTopology (H n) (Bundle.Trivial U (H n))
    Hom ((f : U → X) *ᵖ HT) (Bundle.Trivial U (H n)) := by
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let U := (fixedDisplay b P i).base
  let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  letI := modelTopology (H n) (Bundle.Trivial U (H n))
  let e := trivializationAt (H n) HT i
  refine ⟨fun x ↦ (metricDual (((fixedDisplay b P i).baseMetric g).m
    ((fixedDisplay b P i).e x.val))).comp (e.linearMapAt ℂ x.val), ?_⟩
  let t := (unitTotalHomeomorph (H n) (Bundle.Trivial U (H n))).trans
    (Bundle.Trivial.homeomorphProd U (H n))
  have hb : Continuous (fun z : TotalSpace Unit ((f : U → X) *ᵖ HT) ↦ z.proj) :=
    continuous_fst.comp (inducing_pullbackTotalSpaceEmbedding Unit HT f).continuous
  have hc := display_tangent_coordinates_continuous (P := P) b i
  have hd := (display_metricDual_continuous g (fixedDisplay b P i)).comp (hb.prodMk hc)
  have hp := hb.prodMk hd
  apply (t.symm.continuous.comp hp).congr
  intro z
  have hz : z.proj.val ∈ e.baseSet := (fixedDisplay b P i).source z.proj.property
  change (⟨z.proj, metricDual _ ((e ⟨z.proj.val, z.snd⟩).2)⟩ :
      TotalSpace Unit (Bundle.Trivial U (H n))) =
    ⟨z.proj, metricDual _ ((e.linearMapAt ℂ z.proj.val) z.snd)⟩
  have hcoord : (e.linearMapAt ℂ z.proj.val) z.snd = (e ⟨z.proj.val, z.snd⟩).2 := by
    exact congrFun (e.coe_linearMapAt_of_mem (R := ℂ) hz) z.snd
  exact congrArg (fun v ↦ (⟨z.proj, metricDual _ v⟩ : TotalSpace Unit (Bundle.Trivial U (H n)))) hcoord.symm
