module

public import ComplexGeometryHRR.SplitFiber
public import AtiyahSinger.Topology.BundlePullback
public import AtiyahSinger.Topology.ComplexificationBundle
public import AtiyahSinger.Topology.BundleSum

@[expose] public section

/-! Split complexifications of real bundles with a specified continuous
identification of their fibers with the underlying real spaces. -/

noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open scoped TensorProduct

universe u

attribute [local instance] sumTopology isFiniteRank_sum

variable {X : Type u} [TopologicalSpace X]

theorem continuous_fiber_sum {Y : Type u} [TopologicalSpace Y] (p : C(Y, X))
    {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    (a d : ∀ y, E (p y))
    (ha : Continuous (fun y ↦ (⟨p y, a y⟩ : TotalSpace Unit E)))
    (hd : Continuous (fun y ↦ (⟨p y, d y⟩ : TotalSpace Unit E)))
    (c : ℂ) :
    Continuous (fun y ↦ (⟨p y, a y + c • d y⟩ : TotalSpace Unit E)) := by
  let P := (p : Y → X) *ᵖ E
  let := isFiniteRank_pullback (E := E) p
  have ha' : Continuous (fun y ↦ (⟨y, a y⟩ : TotalSpace Unit P)) :=
    (inducing_pullbackTotalSpaceEmbedding Unit E p).continuous_iff.mpr (continuous_id.prodMk ha)
  have hd' : Continuous (fun y ↦ (⟨y, d y⟩ : TotalSpace Unit P)) :=
    (inducing_pullbackTotalSpaceEmbedding Unit E p).continuous_iff.mpr (continuous_id.prodMk hd)
  exact (Pullback.continuous_lift Unit E p).comp
    (continuous_add_section P a (fun y ↦ c • d y) ha'
      (continuous_smul_section P (ContinuousMap.const Y c) d hd'))

variable (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (V : X → Type u) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace W V)]
  [FiberBundle W V] [VectorBundle ℝ W V]
  (E : X → Type u) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]

/-- Complexification of the real bundle maps to the original bundle and
its conjugate. All three topologies are the given total-space topologies. -/
def split_bundle (f : ∀ x, V x ≃ₗ[ℝ] E x)
    (hf : Continuous (fun z : TotalSpace W V ↦
      (⟨z.proj, f z.proj z.snd⟩ : TotalSpace Unit E))) :
    letI := complexificationTopology W V
    Iso (fun x ↦ ℂ ⊗[ℝ] V x) (E ×ᵇ (fun x ↦ Bar (E x))) := by
  letI := complexificationTopology W V
  letI := isFiniteRank_complexification W V
  let Cx := fun x ↦ ℂ ⊗[ℝ] V x
  let Y := TotalSpace Unit Cx
  let p : C(Y, X) := ⟨π Unit Cx, continuous_proj (E := Cx)⟩
  let a (z : Y) := f z.proj (complexificationReIm (V z.proj) z.snd).1
  let d (z : Y) := f z.proj (complexificationReIm (V z.proj) z.snd).2
  have hpair := (FiberBundle.Prod.isInducing_diag W V W V).continuous.comp
    (complexificationDoubleTotalHomeomorph W V).continuous
  have ha : Continuous (fun z : Y ↦ (⟨p z, a z⟩ : TotalSpace Unit E)) := hf.comp hpair.fst
  have hd : Continuous (fun z : Y ↦ (⟨p z, d z⟩ : TotalSpace Unit E)) := hf.comp hpair.snd
  have hc := continuous_fiber_sum p a d ha hd
  let L : Hom Cx (E ×ᵇ (fun x ↦ Bar (E x))) :=
    { linearMap := fun x ↦ splitComplex (f x)
      continuous_total := by
        apply continuous_induced_rng.mpr
        have hminus := (Bar.continuous_conjugate E).comp (hc (-Complex.I))
        apply ((hc Complex.I).prodMk hminus).congr
        intro z
        dsimp only [Function.comp_apply]
        rw [splitComplex_apply]
        simp only [neg_smul, sub_eq_add_neg]
        rfl }
  exact L.toIso fun x ↦ splitComplex_bijective (f x)

end IndexInterop
