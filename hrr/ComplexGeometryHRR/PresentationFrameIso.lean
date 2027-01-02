module

public import ComplexGeometryHRR.SurfaceDetFrames
import Mathlib.RingTheory.PicardGroup
public import ANNS.ChapterIII.BundlePresentation
public import AtiyahSinger.Topology.ModelBundleTopology
public import TauCeti.Topology.VectorBundle.Pullback

@[expose] public section

/-! The actual holomorphic frame as a continuous bundle isomorphism on
its own open base. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open scoped Bundle Topology
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H r) V)] (P : HolBundle.Presentation A V r)

/-- Read the original frame over its whole base. -/
def presentationFrameHom (i : P.I) :
    letI := modelTopology (H r) V
    let U := P.U i
    let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
    letI := modelTopology (H r) (Bundle.Trivial U (H r))
    Hom ((f : U → X) *ᵖ V) (Bundle.Trivial U (H r)) := by
  let := modelTopology (H r) V
  let U := P.U i
  let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let := modelTopology (H r) (Bundle.Trivial U (H r))
  let t := P.e i
  let := P.linear i
  refine ⟨fun x ↦ t.linearMapAt ℂ x.val, ?_⟩
  let k := (unitTotalHomeomorph (H r) (Bundle.Trivial U (H r))).trans
    (Bundle.Trivial.homeomorphProd U (H r))
  have hv : Continuous (fun z : TotalSpace Unit ((f : U → X) *ᵖ V) ↦
      (⟨z.proj.val, z.snd⟩ : TotalSpace (H r) V)) :=
    (show Continuous (unitTotalEquiv (H r) V) from continuous_induced_dom).comp
      (continuous_snd.comp (inducing_pullbackTotalSpaceEmbedding Unit V f).continuous)
  have hc : Continuous (fun z : TotalSpace Unit ((f : U → X) *ᵖ V) ↦ (t ⟨z.proj.val, z.snd⟩).2) := by
    apply continuous_snd.comp (t.continuousOn.comp_continuous hv ?_)
    intro z
    exact t.mem_source.mpr z.proj.property
  have hb : Continuous (fun z : TotalSpace Unit ((f : U → X) *ᵖ V) ↦ z.proj) :=
    continuous_fst.comp (inducing_pullbackTotalSpaceEmbedding Unit V f).continuous
  apply (k.symm.continuous.comp (hb.prodMk hc)).congr
  intro z
  have he : (t.linearMapAt ℂ z.proj.val) z.snd = (t ⟨z.proj.val, z.snd⟩).2 :=
    congrFun (t.coe_linearMapAt_of_mem (R := ℂ) z.proj.property) z.snd
  exact congrArg (fun v ↦ (⟨z.proj, v⟩ : TotalSpace Unit (Bundle.Trivial U (H r)))) he.symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The inverse is continuous by finite rank and the pointwise frame isomorphism. -/
def presentationFrameIso (i : P.I) :
    letI := modelTopology (H r) V
    let U := P.U i
    let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
    letI := modelTopology (H r) (Bundle.Trivial U (H r))
    Iso ((f : U → X) *ᵖ V) (Bundle.Trivial U (H r)) := by
  letI := modelTopology (H r) V
  letI := coefficient_finite P
  let U := P.U i
  let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  letI := modelTopology (H r) (Bundle.Trivial U (H r))
  letI := isFiniteRank_model (H r) (Bundle.Trivial U (H r))
  letI := isFiniteRank_pullback (E := V) f
  apply (presentationFrameHom P i).toIso
  intro x
  let := P.linear i
  change Function.Bijective ((P.e i).linearMapAt ℂ x.val)
  rw [(P.e i).linearMapAt_def_of_mem x.property]
  exact ((P.e i).linearEquivAt ℂ x.val x.property).bijective

end IndexInterop
