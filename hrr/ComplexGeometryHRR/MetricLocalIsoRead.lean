module

public import ComplexGeometryHRR.MetricFactorComposition

@[expose] public section

/-! The fiber maps of the continuous isomorphisms are the original
trivialization maps, not merely unspecified bijections. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open ComplexGeometry.DolParityCoordinates
open scoped Bundle Manifold Topology TensorProduct
attribute [local instance] holTangentNorm holTangentNormedSpace

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (b : A.Pure n) (g : Fundamental.Metric b)
local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

theorem tangentMetricIso_apply (i : X) :
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    let U := (fixedDisplay b P i).base
    letI := modelTopology (H n) (Bundle.Trivial U (H n))
    ∀ (x : U) (v : HT x.val),
      (displayTangentMetricIso (P := P) b g i).linearEquiv x v =
        metricDual (((fixedDisplay b P i).baseMetric g).m ((fixedDisplay b P i).e x.val))
          ((trivializationAt (H n) HT i).linearEquivAt ℂ x.val ((fixedDisplay b P i).source x.property) v) := by
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let U := (fixedDisplay b P i).base
  let := modelTopology (H n) (Bundle.Trivial U (H n))
  dsimp only
  intro x v
  let t := trivializationAt (H n) HT i
  have hx : x.val ∈ t.baseSet := (fixedDisplay b P i).source x.property
  change metricDual _ ((t.linearMapAt ℂ x.val) v) = _
  rw [t.linearMapAt_def_of_mem hx]
  rfl

theorem coefficientIso_apply (i : X) :
    letI := modelTopology (H r) V
    let U := (fixedDisplay b P i).base
    letI := modelTopology (H r) (Bundle.Trivial U (H r))
    ∀ (x : U) (v : V x.val), (displayCoefficientIso (P := P) b i).linearEquiv x v =
      P.frameEquiv (P.cover i).choose x.val x.property.2 v := by
  let := modelTopology (H r) V
  let U := (fixedDisplay b P i).base
  let := modelTopology (H r) (Bundle.Trivial U (H r))
  dsimp only
  intro x v
  rfl
