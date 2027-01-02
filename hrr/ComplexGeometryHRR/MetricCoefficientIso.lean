module

public import ComplexGeometryHRR.MetricDisplayPointFormula
public import ComplexGeometryHRR.ActualCoefficient
public import AtiyahSinger.Topology.ModelBundleTopology
public import ComplexGeometry.Analysis.Dolbeault.FixedDisplay

@[expose] public section

/-! The actual coefficient frame as an isomorphism on the restricted bundle. -/
noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open scoped Bundle Manifold Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (b : A.Pure n)

def displayCoefficientHom (i : X) :
    letI := modelTopology (H r) V
    let U := (fixedDisplay b P i).base
    let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
    letI := modelTopology (H r) (Bundle.Trivial U (H r))
    Hom ((f : U → X) *ᵖ V) (Bundle.Trivial U (H r)) := by
  letI := modelTopology (H r) V
  let U := (fixedDisplay b P i).base
  let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  letI := modelTopology (H r) (Bundle.Trivial U (H r))
  let k := (P.cover i).choose
  let e := P.e k
  letI := P.linear k
  refine ⟨fun x ↦ e.linearMapAt ℂ x.val, ?_⟩
  let t := (unitTotalHomeomorph (H r) (Bundle.Trivial U (H r))).trans
    (Bundle.Trivial.homeomorphProd U (H r))
  have ht : Continuous (fun z : TotalSpace Unit ((f : U → X) *ᵖ V) ↦
      (⟨z.proj.val, z.snd⟩ : TotalSpace (H r) V)) :=
    (show Continuous (unitTotalEquiv (H r) V) from continuous_induced_dom).comp
      (continuous_snd.comp (inducing_pullbackTotalSpaceEmbedding Unit V f).continuous)
  have hc : Continuous (fun z : TotalSpace Unit ((f : U → X) *ᵖ V) ↦ (e ⟨z.proj.val, z.snd⟩).2) := by
    apply continuous_snd.comp (e.continuousOn.comp_continuous ht ?_)
    intro z
    apply e.mem_source.mpr
    exact (fixedDisplay b P i).valid z.proj.property
  have hb : Continuous (fun z : TotalSpace Unit ((f : U → X) *ᵖ V) ↦ z.proj) :=
    continuous_fst.comp (inducing_pullbackTotalSpaceEmbedding Unit V f).continuous
  apply (t.symm.continuous.comp (hb.prodMk hc)).congr
  intro z
  have hz : z.proj.val ∈ e.baseSet := (fixedDisplay b P i).valid z.proj.property
  have he : (e.linearMapAt ℂ z.proj.val) z.snd = (e ⟨z.proj.val, z.snd⟩).2 :=
    congrFun (e.coe_linearMapAt_of_mem (R := ℂ) hz) z.snd
  change (⟨z.proj, (e ⟨z.proj.val, z.snd⟩).2⟩ : TotalSpace Unit (Bundle.Trivial U (H r))) =
    ⟨z.proj, (e.linearMapAt ℂ z.proj.val) z.snd⟩
  exact congrArg (fun v ↦ (⟨z.proj, v⟩ : TotalSpace Unit (Bundle.Trivial U (H r)))) he.symm

def displayCoefficientIso (i : X) :
    letI := modelTopology (H r) V
    let U := (fixedDisplay b P i).base
    let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
    letI := modelTopology (H r) (Bundle.Trivial U (H r))
    Iso ((f : U → X) *ᵖ V) (Bundle.Trivial U (H r)) := by
  letI := modelTopology (H r) V
  letI := coefficient_finite P
  let U := (fixedDisplay b P i).base
  let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  letI := modelTopology (H r) (Bundle.Trivial U (H r))
  letI := isFiniteRank_model (H r) (Bundle.Trivial U (H r))
  letI := isFiniteRank_pullback (E := V) f
  apply (displayCoefficientHom b i).toIso
  intro x
  let k := (P.cover i).choose
  let := P.linear k
  have hx : x.val ∈ (P.e k).baseSet := (fixedDisplay b P i).valid x.property
  change Function.Bijective ((P.e k).linearMapAt ℂ x.val)
  rw [(P.e k).linearMapAt_def_of_mem hx]
  exact ((P.e k).linearEquivAt ℂ x.val hx).bijective
