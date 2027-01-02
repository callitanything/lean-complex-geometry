module

public import ComplexGeometryHRR.MetricLocalCoordinateIso
public import ComplexGeometryHRR.TangentTotal
public import AtiyahSinger.Topology.ModelBundleTopology
public import ComplexGeometry.Analysis.Dolbeault.FixedDisplay

@[expose] public section

/-! Continuity of actual holomorphic tangent coordinates on a display. -/
noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open scoped Bundle Manifold Topology

attribute [local instance] holTangentNorm holTangentNormedSpace

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (b : A.Pure n)

local notation "HT" => (TangentSpace 𝓘(ℂ, H n) : X → Type)

theorem display_tangent_coordinates_continuous (i : X) :
    letI := b.charted
    letI := b.complex 1
    letI := modelTopology (H n) HT
    let U := (fixedDisplay b P i).base
    let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
    Continuous (fun z : TotalSpace Unit ((f : U → X) *ᵖ HT) ↦
      ((trivializationAt (H n) HT i) ⟨z.proj.val, z.snd⟩).2) := by
  let := b.charted
  let := b.complex 1
  let := modelTopology (H n) HT
  let U := (fixedDisplay b P i).base
  let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let e := trivializationAt (H n) HT i
  have ht : Continuous (fun z : TotalSpace Unit ((f : U → X) *ᵖ HT) ↦
      (⟨z.proj.val, z.snd⟩ : TotalSpace (H n) HT)) :=
    (continuous_unitTotalEquiv (H n) HT).comp
      (continuous_snd.comp (inducing_pullbackTotalSpaceEmbedding Unit HT f).continuous)
  have hh : ∀ z : TotalSpace Unit ((f : U → X) *ᵖ HT),
      (⟨z.proj.val, z.snd⟩ : TotalSpace (H n) HT) ∈ e.source := by
    intro z
    apply e.mem_source.mpr
    exact (fixedDisplay b P i).source z.proj.property
  exact continuous_snd.comp (e.continuousOn.comp_continuous ht hh)
