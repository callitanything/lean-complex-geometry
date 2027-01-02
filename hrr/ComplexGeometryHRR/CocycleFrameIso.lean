module

public import ComplexGeometryHRR.PresentationFrameIso
public import ComplexGeometryHRR.CocycleKClass
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.LineBundle.Bundle
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Topology.VectorBundle.Pullback

@[expose] public section

/-! The actual line-cocycle bundle in one of its original frames. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle ComplexGeometry
open scoped Bundle Topology
attribute [local instance] normOnFiber scalarsOnFiber
variable {E X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (L : LineCocycle E X ι)
local instance : TopologicalSpace (TotalSpace Unit L.bundleCore.Fiber) := unitTopology L.bundleCore.Fiber
local instance : IsFiniteRank L.bundleCore.Fiber := line_finite L.bundleCore.Fiber

/-- Read a cocycle line in the selected frame over its actual domain. -/
def cocycleFrameHom (i : ι) :
    let U := L.domain i
    let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
    letI := modelTopology ℂ (Bundle.Trivial U ℂ)
    Hom ((f : U → X) *ᵖ L.bundleCore.Fiber) (Bundle.Trivial U ℂ) := by
  let U := L.domain i
  let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let := modelTopology ℂ (Bundle.Trivial U ℂ)
  let t := L.bundleCore.localTriv i
  letI : (L.bundleCore.localTriv i).IsLinear ℂ := inferInstance
  refine ⟨fun x ↦ t.linearMapAt ℂ x.val, ?_⟩
  let k := (unitTotalHomeomorph ℂ (Bundle.Trivial U ℂ)).trans (Bundle.Trivial.homeomorphProd U ℂ)
  have hv : Continuous (fun z : TotalSpace Unit ((f : U → X) *ᵖ L.bundleCore.Fiber) ↦
      (⟨z.proj.val, z.snd⟩ : TotalSpace ℂ L.bundleCore.Fiber)) :=
    (toModel L.bundleCore.Fiber).continuous.comp
      (continuous_snd.comp (inducing_pullbackTotalSpaceEmbedding Unit L.bundleCore.Fiber f).continuous)
  have hc : Continuous (fun z : TotalSpace Unit ((f : U → X) *ᵖ L.bundleCore.Fiber) ↦
      (t ⟨z.proj.val, z.snd⟩).2) := by
    apply continuous_snd.comp (t.continuousOn.comp_continuous hv ?_)
    intro z
    exact t.mem_source.mpr z.proj.property
  have hb : Continuous (fun z : TotalSpace Unit ((f : U → X) *ᵖ L.bundleCore.Fiber) ↦ z.proj) :=
    continuous_fst.comp (inducing_pullbackTotalSpaceEmbedding Unit L.bundleCore.Fiber f).continuous
  apply (k.symm.continuous.comp (hb.prodMk hc)).congr
  intro z
  have he : (t.linearMapAt ℂ z.proj.val) z.snd = (t ⟨z.proj.val, z.snd⟩).2 :=
    congrFun (t.coe_linearMapAt_of_mem (R := ℂ) z.proj.property) z.snd
  exact congrArg (fun v ↦ (⟨z.proj, v⟩ : TotalSpace Unit (Bundle.Trivial U ℂ))) he.symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The cocycle frame is a topological complex bundle isomorphism. -/
def cocycleFrameIso (i : ι) :
    let U := L.domain i
    let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
    letI := modelTopology ℂ (Bundle.Trivial U ℂ)
    Iso ((f : U → X) *ᵖ L.bundleCore.Fiber) (Bundle.Trivial U ℂ) := by
  let U := L.domain i
  let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  letI := modelTopology ℂ (Bundle.Trivial U ℂ)
  letI := isFiniteRank_model ℂ (Bundle.Trivial U ℂ)
  letI := isFiniteRank_pullback (E := L.bundleCore.Fiber) f
  apply (cocycleFrameHom L i).toIso
  intro x
  let : (L.bundleCore.localTriv i).IsLinear ℂ := inferInstance
  change Function.Bijective ((L.bundleCore.localTriv i).linearMapAt ℂ x.val)
  rw [(L.bundleCore.localTriv i).linearMapAt_def_of_mem x.property]
  exact ((L.bundleCore.localTriv i).linearEquivAt ℂ x.val x.property).bijective

end IndexInterop
