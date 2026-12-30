module

public import ComplexGeometryHRR.MetricTangentHom

@[expose] public section

/-! The local metric dual is an isomorphism on the actual restricted tangent bundle. -/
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

def displayTangentMetricIso (i : X) :
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    let U := (fixedDisplay b P i).base
    let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
    letI := modelTopology (H n) (Bundle.Trivial U (H n))
    Iso ((f : U → X) *ᵖ HT) (Bundle.Trivial U (H n)) := by
  letI := b.charted
  letI := b.complex 1
  letI := modelTopology (H n) HT
  letI := isFiniteRank_model (H n) HT
  let U := (fixedDisplay b P i).base
  let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  letI := modelTopology (H n) (Bundle.Trivial U (H n))
  letI := isFiniteRank_model (H n) (Bundle.Trivial U (H n))
  letI := isFiniteRank_pullback (E := HT) f
  apply (displayTangentMetricHom b g i).toIso
  intro x
  let e := trivializationAt (H n) HT i
  have hx : x.val ∈ e.baseSet := (fixedDisplay b P i).source x.property
  have he : Function.Bijective (e.linearMapAt ℂ x.val) := by
    rw [e.linearMapAt_def_of_mem hx]
    exact (e.linearEquivAt ℂ x.val hx).bijective
  exact (display_metricDual_bijective g (fixedDisplay b P i) x).comp he
