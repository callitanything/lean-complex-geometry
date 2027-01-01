module
public import ComplexGeometry.LineBundle.Section.OfBundle
public import ComplexGeometry.LineBundle.Bundle

/-!
# The total space of a line bundle reconstructed from preferred frames

The original holomorphic line bundle and the bundle glued from its preferred
trivializations have biholomorphic total spaces. The comparison preserves the
base and is complex-linear on each fiber. Its action on sections agrees with
the existing section equivalences. The base model, the base and the fibers can
lie in arbitrary universes. No compactness, separation, or finite-dimensional
base model is assumed.
-/

open ComplexGeometry Bundle TopologicalSpace Function
open scoped Manifold ContDiff Bundle Classical Topology
public noncomputable section
namespace ComplexGeometry.LineCocycle

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  (V : M → Type*) [TopologicalSpace (TotalSpace ℂ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ,E)]

private def toTotal (z : TotalSpace ℂ V) : TotalSpace ℂ (ofBundle E V).bundleCore.Fiber :=
  ⟨z.proj, bundleCoord V z.proj z.2⟩

private def fromTotal (z : TotalSpace ℂ (ofBundle E V).bundleCore.Fiber) : TotalSpace ℂ V :=
  ⟨z.proj, (bundleCoord V z.proj).symm z.2⟩

private theorem total_left (z : TotalSpace ℂ V) : fromTotal E V (toTotal E V z) = z := by
  cases z with
  | mk x v =>
    change TotalSpace.mk' ℂ x ((bundleCoord V x).symm (bundleCoord V x v)) = _
    rw [LinearEquiv.symm_apply_apply]

private theorem total_right (z : TotalSpace ℂ (ofBundle E V).bundleCore.Fiber) :
    toTotal E V (fromTotal E V z) = z := by
  cases z with
  | mk x v =>
    change TotalSpace.mk' ℂ x (show (ofBundle E V).bundleCore.Fiber x from
      bundleCoord V x ((bundleCoord V x).symm v)) = TotalSpace.mk' ℂ x v
    exact congrArg (fun w : (ofBundle E V).bundleCore.Fiber x ↦ TotalSpace.mk' ℂ x w)
      ((bundleCoord V x).apply_symm_apply v)

private theorem chart_to (x : M) (z : TotalSpace ℂ V)
    (hz : z.proj ∈ (trivializationAt ℂ V x).baseSet) :
    (trivializationAt ℂ (ofBundle E V).bundleCore.Fiber x (toTotal E V z)).2 =
      (trivializationAt ℂ V x z).2 := by
  let s : ∀ y, V y := Function.update (fun _ ↦ 0) z.proj z.2
  have hs : s z.proj = z.2 := by simp [s]
  have h := ofBundle_coeff E V s x z.proj hz
  rw [hs] at h
  change (ofBundle E V).factor z.proj x z.proj * bundleCoord V z.proj z.2 = _
  unfold LineCocycle.coeff at h
  dsimp only at h
  rw [hs] at h
  exact h

private theorem chart_from (x : M) (z : TotalSpace ℂ (ofBundle E V).bundleCore.Fiber)
    (hz : z.proj ∈ (trivializationAt ℂ V x).baseSet) :
    (trivializationAt ℂ V x (fromTotal E V z)).2 =
      (trivializationAt ℂ (ofBundle E V).bundleCore.Fiber x z).2 := by
  have h := chart_to E V x (fromTotal E V z) hz
  rw [total_right] at h
  exact h.symm

private theorem smooth_to : ContMDiff (𝓘(ℂ,E).prod 𝓘(ℂ)) (𝓘(ℂ,E).prod 𝓘(ℂ)) ∞
    (toTotal E V) := by
  intro z
  have h := (contMDiffAt_totalSpace_iff (f := id) (x₀ := z)).mp
    (contMDiffAt_id : ContMDiffAt (𝓘(ℂ,E).prod 𝓘(ℂ)) (𝓘(ℂ,E).prod 𝓘(ℂ)) ∞ id z)
  apply contMDiffAt_totalSpace_iff.mpr
  refine ⟨h.1, ?_⟩
  apply h.2.congr_of_eventuallyEq
  filter_upwards [((trivializationAt ℂ V z.proj).open_baseSet.preimage
    (FiberBundle.continuous_proj ℂ V)).mem_nhds (mem_baseSet_trivializationAt ℂ V z.proj)] with w hw
  exact chart_to E V z.proj w hw

private theorem smooth_from : ContMDiff (𝓘(ℂ,E).prod 𝓘(ℂ)) (𝓘(ℂ,E).prod 𝓘(ℂ)) ∞
    (fromTotal E V) := by
  intro z
  have h := (contMDiffAt_totalSpace_iff (f := id) (x₀ := z)).mp
    (contMDiffAt_id : ContMDiffAt (𝓘(ℂ,E).prod 𝓘(ℂ)) (𝓘(ℂ,E).prod 𝓘(ℂ)) ∞ id z)
  apply contMDiffAt_totalSpace_iff.mpr
  refine ⟨h.1, ?_⟩
  apply h.2.congr_of_eventuallyEq
  filter_upwards [((trivializationAt ℂ V z.proj).open_baseSet.preimage
    (FiberBundle.continuous_proj ℂ (ofBundle E V).bundleCore.Fiber)).mem_nhds
      (mem_baseSet_trivializationAt ℂ V z.proj)] with w hw
  exact chart_from E V z.proj w hw

/-- A holomorphic line bundle and the line glued from its preferred frames have biholomorphic total spaces. -/
def ofBundleTotalDiffeomorph : TotalSpace ℂ V ≃ₘ⟮𝓘(ℂ,E).prod 𝓘(ℂ), 𝓘(ℂ,E).prod 𝓘(ℂ)⟯
    TotalSpace ℂ (ofBundle E V).bundleCore.Fiber where
  toFun := toTotal E V
  invFun := fromTotal E V
  left_inv := total_left E V
  right_inv := total_right E V
  contMDiff_toFun := smooth_to E V
  contMDiff_invFun := smooth_from E V

/-- The comparison preserves the base point. -/
theorem ofBundleTotalDiffeomorph_proj (z : TotalSpace ℂ V) :
    (ofBundleTotalDiffeomorph E V z).proj = z.proj := by rfl

/-- The inverse comparison preserves the base point. -/
theorem ofBundleTotalDiffeomorph_symm_proj
    (z : TotalSpace ℂ (ofBundle E V).bundleCore.Fiber) :
    ((ofBundleTotalDiffeomorph E V).symm z).proj = z.proj := by rfl

/-- The comparison reads a vector in the preferred frame. -/
theorem ofBundleTotalDiffeomorph_apply (x : M) (v : V x) :
    ofBundleTotalDiffeomorph E V (TotalSpace.mk' ℂ x v) =
      TotalSpace.mk' ℂ x (bundleCoord V x v : (ofBundle E V).bundleCore.Fiber x) := by rfl

/-- The inverse comparison recovers a vector from its preferred coordinate. -/
theorem ofBundleTotalDiffeomorph_symm_apply (x : M) (v : (ofBundle E V).bundleCore.Fiber x) :
    (ofBundleTotalDiffeomorph E V).symm (TotalSpace.mk' ℂ x v) =
      TotalSpace.mk' ℂ x ((bundleCoord V x).symm v) := by rfl

/-- The forward comparison is additive on every fiber. -/
theorem ofBundleTotalDiffeomorph_add (x : M) (u v : V x) :
    ofBundleTotalDiffeomorph E V (TotalSpace.mk' ℂ x (u + v)) =
      TotalSpace.mk' ℂ x
        (bundleCoord V x u + bundleCoord V x v : (ofBundle E V).bundleCore.Fiber x) := by
  rw [ofBundleTotalDiffeomorph_apply, map_add]

/-- The forward comparison is complex-linear on every fiber. -/
theorem ofBundleTotalDiffeomorph_smul (x : M) (c : ℂ) (v : V x) :
    (ofBundleTotalDiffeomorph E V (TotalSpace.mk' ℂ x (c • v))).2 =
      c • (ofBundleTotalDiffeomorph E V (TotalSpace.mk' ℂ x v)).2 := by
  exact map_smul (bundleCoord V x) c v

/-- The total-space comparison acts on sections by the two section equivalences. -/
theorem ofBundleTotalDiffeomorph_section (s : ContMDiffSection 𝓘(ℂ,E) ℂ ∞ V) (x : M) :
    ofBundleTotalDiffeomorph E V (TotalSpace.mk' ℂ x (s x)) =
      TotalSpace.mk' ℂ x ((ofBundle E V).sectionsEquiv (ofBundleSectionsEquiv E V s) x) := by
  rw [ofBundleTotalDiffeomorph_apply]
  congr 1

end ComplexGeometry.LineCocycle
