module

public import ComplexGeometry.LineBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# A presentation of any holomorphic bundle with model fiber ℂ

Use the preferred trivializations of the given bundle. Their continuous
linear changes of frame are determined by their values at one. This
recovers the holomorphic sections of the original bundle.
-/

@[expose] public noncomputable section

open Bundle FiberBundle Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  (V : M → Type*) [TopologicalSpace (TotalSpace ℂ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]

/-- Coordinate in the trivialization chosen at the given point. -/
def bundleCoord (x : M) : V x ≃ₗ[ℂ] ℂ :=
  (trivializationAt ℂ V x).linearEquivAt ℂ x (mem_baseSet_trivializationAt ℂ V x)

/-- The multiplier of a linear change of coordinates of the complex line. -/
def bundleFactor (i j x : M) : ℂ :=
  (trivializationAt ℂ V i).coordChangeL ℂ (trivializationAt ℂ V j) x 1

private theorem bundleFactor_mul (i j x : M) (z : ℂ) :
    bundleFactor V i j x * z =
      (trivializationAt ℂ V i).coordChangeL ℂ (trivializationAt ℂ V j) x z := by
  have h := (trivializationAt ℂ V i).coordChangeL ℂ (trivializationAt ℂ V j) x |>.map_smul z (1 : ℂ)
  simpa [bundleFactor, smul_eq_mul, mul_comm] using h.symm

/-- Present an existing holomorphic line bundle using its trivializations. -/
def ofBundle : LineCocycle E M M where
  domain i := ⟨(trivializationAt ℂ V i).baseSet, (trivializationAt ℂ V i).open_baseSet⟩
  indexAt := id
  mem_domain := mem_baseSet_trivializationAt ℂ V
  factor := bundleFactor V
  regular := by
    intro i j
    exact (contMDiffOn_coordChangeL (trivializationAt ℂ V i)
      (trivializationAt ℂ V j)).clm_apply contMDiffOn_const
  self := by
    intro i x hx
    simp [bundleFactor, Trivialization.coe_coordChangeL _ _ ⟨hx, hx⟩]
  comp := by
    intro i j k x hi hj hk
    rw [bundleFactor_mul]
    unfold bundleFactor
    rw [Trivialization.coe_coordChangeL _ _ ⟨hi, hk⟩,
      Trivialization.coe_coordChangeL _ _ ⟨hj, hk⟩,
      Trivialization.coe_coordChangeL _ _ ⟨hi, hj⟩]
    change (trivializationAt ℂ V k).linearEquivAt ℂ x hk
      ((trivializationAt ℂ V i).linearEquivAt ℂ x hi |>.symm 1) =
      (trivializationAt ℂ V k).linearEquivAt ℂ x hk
        ((trivializationAt ℂ V j).linearEquivAt ℂ x hj |>.symm
          ((trivializationAt ℂ V j).linearEquivAt ℂ x hj
            ((trivializationAt ℂ V i).linearEquivAt ℂ x hi |>.symm 1)))
    rw [LinearEquiv.symm_apply_apply]

theorem ofBundle_coeff (s : ∀ x, V x) (i x : M) (hx : x ∈ (ofBundle E V).domain i) :
    (ofBundle E V).coeff (fun y ↦ bundleCoord V y (s y)) i x =
      (trivializationAt ℂ V i ⟨x, s x⟩).2 := by
  change bundleFactor V x i x * bundleCoord V x (s x) = _
  rw [bundleFactor_mul]
  unfold bundleCoord
  rw [Trivialization.coe_coordChangeL _ _ ⟨mem_baseSet_trivializationAt ℂ V x, hx⟩]
  change (trivializationAt ℂ V i).linearEquivAt ℂ x hx
    ((trivializationAt ℂ V x).linearEquivAt ℂ x (mem_baseSet_trivializationAt ℂ V x) |>.symm
      ((trivializationAt ℂ V x).linearEquivAt ℂ x (mem_baseSet_trivializationAt ℂ V x) (s x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem mem_ofBundle_sections_iff (s : ∀ x, V x) :
    (fun x ↦ bundleCoord V x (s x)) ∈ (ofBundle E V).sections ↔
      ContMDiff 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ)) ∞ (fun x ↦ TotalSpace.mk' ℂ x (s x)) := by
  have he (p : M) : (fun x ↦ (ofBundle E V).coeff (fun y ↦ bundleCoord V y (s y)) p x) =ᶠ[𝓝 p]
      (fun x ↦ (trivializationAt ℂ V p ⟨x, s x⟩).2) := by
    filter_upwards [(trivializationAt ℂ V p).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt ℂ V p)] with x hx
    exact ofBundle_coeff E V s p x hx
  constructor
  · intro h p
    apply (contMDiffAt_section_iff p).mpr
    exact (((ofBundle E V).mem_sections_iff_at_index.mp h) p).congr_of_eventuallyEq (he p).symm
  · intro h
    apply (ofBundle E V).mem_sections_iff_at_index.mpr
    intro p
    exact ((contMDiffAt_section_iff p).mp (h p)).congr_of_eventuallyEq (he p)

/-- The change of presentation on holomorphic sections. -/
def ofBundleSectionsEquiv :
    ContMDiffSection 𝓘(ℂ, E) ℂ ∞ V ≃ₗ[ℂ] (ofBundle E V).sections where
  toFun s := ⟨fun x ↦ bundleCoord V x (s x), (mem_ofBundle_sections_iff E V s).mpr s.contMDiff⟩
  invFun t := ⟨fun x ↦ (bundleCoord V x).symm (t.val x), by
    apply (mem_ofBundle_sections_iff E V _).mp
    simpa only [LinearEquiv.apply_symm_apply] using t.property
  ⟩
  left_inv := by
    intro s
    ext x
    exact (bundleCoord V x).symm_apply_apply (s x)
  right_inv := by
    intro t
    apply Subtype.ext
    funext x
    exact (bundleCoord V x).apply_symm_apply (t.val x)
  map_add' := by
    intro s t
    apply Subtype.ext
    funext x
    exact map_add (bundleCoord V x) (s x) (t x)
  map_smul' := by
    intro c s
    apply Subtype.ext
    funext x
    exact map_smul (bundleCoord V x) c (s x)

/-- The section comparison evaluates in the preferred frame at each point. -/
@[simp]
theorem ofBundleSectionsEquiv_apply (s : ContMDiffSection 𝓘(ℂ, E) ℂ ∞ V) (x : M) :
    (ofBundleSectionsEquiv E V s).val x = bundleCoord V x (s x) := by
  rfl

end ComplexGeometry.LineCocycle
