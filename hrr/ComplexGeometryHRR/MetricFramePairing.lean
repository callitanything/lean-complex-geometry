module

public import ComplexGeometryHRR.MetricFrameSections
public import ANNS.ChapterIII.BundlePresentation
public import AtiyahSinger.Topology.HermitianFixedRankModel

@[expose] public section

/-! Joint continuity of the original Hermitian form evaluated on a fixed
local frame vector. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open scoped Bundle InnerProductSpace
attribute [local instance] sumTopology
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H r) V)] (P : HolBundle.Presentation A V r)

/-- Pair a varying original vector with a fixed vector in the actual frame. -/
theorem continuous_frame_pairing (h : letI := modelTopology (H r) V; ContinuousHermitianMetric V)
    (i : P.I) (v : H r) :
    letI := modelTopology (H r) V
    letI : ∀ x, NormedAddCommGroup (V x) := h.fiberNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℂ (V x) := h.fiberInnerProductSpace
    let W := {z : TotalSpace Unit V // z.proj ∈ P.U i}
    Continuous (fun z : W ↦ inner ℂ z.val.snd (P.write i z.val.proj v)) := by
  let := modelTopology (H r) V
  let := h.isFiniteRank
  let := h.fiberNormedAddCommGroup
  let := h.fiberInnerProductSpace
  let W := {z : TotalSpace Unit V // z.proj ∈ P.U i}
  let base : W → P.U i := fun z ↦ ⟨z.val.proj, z.property⟩
  have hb : Continuous base := ((continuous_proj (E := V)).comp continuous_subtypeVal).subtype_mk _
  have hs : Continuous (fun z : W ↦
      (⟨z.val.proj, P.write i z.val.proj v⟩ : TotalSpace Unit V)) :=
    (continuous_frame_vector P i v).comp hb
  have hp : Continuous (fun z : W ↦
      (⟨z.val.proj, (z.val.snd, P.write i z.val.proj v)⟩ : TotalSpace Unit (V ×ᵇ V))) := by
    apply continuous_induced_rng.mpr
    exact continuous_subtypeVal.prodMk hs
  exact h.continuous_pairing.comp hp

end IndexInterop
