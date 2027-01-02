module

public import ComplexGeometryHRR.MetricCoefficientIso
public import AtiyahSinger.Topology.ModelBundleTopology
public import ComplexGeometry.Analysis.Dolbeault.ParityCoordinates

@[expose] public section

/-! The actual Dolbeault product core in a fixed local trivialization. -/
noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe ComplexGeometry.DolCoordinates
open ComplexGeometry.DolParityCoordinates
open scoped Bundle Manifold Topology

local instance coreFiberNorm {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Z : VectorBundleCore ℂ B F B) (x : B) : NormedAddCommGroup (Z.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup F)

local instance coreFiberNormedSpace {B F : Type} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Z : VectorBundleCore ℂ B F B) (x : B) : NormedSpace ℂ (Z.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ F)

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (b : A.Pure n)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (δ : ZMod 2) (e : F ≃L[ℂ] ComplexGeometry.DolParityCoordinates.Model n r δ.val)

def displayDolbeaultHom (i : X) :
    let D := (productCore b P 0 (degree δ.val) e).Fiber
    letI := modelTopology F D
    let U := (fixedDisplay b P i).base
    let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
    letI := modelTopology F (Bundle.Trivial U F)
    Hom ((f : U → X) *ᵖ D) (Bundle.Trivial U F) := by
  let D := (productCore b P 0 (degree δ.val) e).Fiber
  letI := modelTopology F D
  let U := (fixedDisplay b P i).base
  let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  letI := modelTopology F (Bundle.Trivial U F)
  let d := (productCore b P 0 (degree δ.val) e).localTriv i
  refine ⟨fun x ↦ d.linearMapAt ℂ x.val, ?_⟩
  let t := (unitTotalHomeomorph F (Bundle.Trivial U F)).trans (Bundle.Trivial.homeomorphProd U F)
  have ht : Continuous (fun z : TotalSpace Unit ((f : U → X) *ᵖ D) ↦
      (⟨z.proj.val, z.snd⟩ : TotalSpace F D)) :=
    (continuous_unitTotalEquiv F D).comp
      (continuous_snd.comp (inducing_pullbackTotalSpaceEmbedding Unit D f).continuous)
  have hc : Continuous (fun z : TotalSpace Unit ((f : U → X) *ᵖ D) ↦ (d ⟨z.proj.val, z.snd⟩).2) := by
    apply continuous_snd.comp (d.continuousOn.comp_continuous ht ?_)
    intro z
    apply d.mem_source.mpr
    exact z.proj.property
  have hb : Continuous (fun z : TotalSpace Unit ((f : U → X) *ᵖ D) ↦ z.proj) :=
    continuous_fst.comp (inducing_pullbackTotalSpaceEmbedding Unit D f).continuous
  apply (t.symm.continuous.comp (hb.prodMk hc)).congr
  intro z
  have hz : z.proj.val ∈ d.baseSet := z.proj.property
  have he : (d.linearMapAt ℂ z.proj.val) z.snd = (d ⟨z.proj.val, z.snd⟩).2 :=
    congrFun (d.coe_linearMapAt_of_mem (R := ℂ) hz) z.snd
  change (⟨z.proj, (d ⟨z.proj.val, z.snd⟩).2⟩ : TotalSpace Unit (Bundle.Trivial U F)) =
    ⟨z.proj, (d.linearMapAt ℂ z.proj.val) z.snd⟩
  exact congrArg (fun v ↦ (⟨z.proj, v⟩ : TotalSpace Unit (Bundle.Trivial U F))) he.symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
def displayDolbeaultIso (i : X) :
    let D := (productCore b P 0 (degree δ.val) e).Fiber
    letI := modelTopology F D
    let U := (fixedDisplay b P i).base
    let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
    letI := modelTopology F (Bundle.Trivial U F)
    Iso ((f : U → X) *ᵖ D) (Bundle.Trivial U F) := by
  let D := (productCore b P 0 (degree δ.val) e).Fiber
  letI := modelTopology F D
  letI : FiberBundle F D := (productCore b P 0 (degree δ.val) e).fiberBundle
  letI : VectorBundle ℂ F D := (productCore b P 0 (degree δ.val) e).vectorBundle
  letI := isFiniteRank_model F D
  let U := (fixedDisplay b P i).base
  let f : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  letI := modelTopology F (Bundle.Trivial U F)
  letI := isFiniteRank_model F (Bundle.Trivial U F)
  letI := isFiniteRank_pullback (E := D) f
  apply (displayDolbeaultHom b δ e i).toIso
  intro x
  let d := (productCore b P 0 (degree δ.val) e).localTriv i
  have hx : x.val ∈ d.baseSet := x.property
  change Function.Bijective (d.linearMapAt ℂ x.val)
  rw [d.linearMapAt_def_of_mem hx]
  exact (d.linearEquivAt ℂ x.val hx).bijective
