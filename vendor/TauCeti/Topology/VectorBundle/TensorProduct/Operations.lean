/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/TensorProduct/Operations.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Topology.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.TensorProduct.Basic

/-!
# Categorical operations and dual-tensor-hom isomorphism for tensor-product bundles

For finite-rank topological vector bundles over a complete nontrivially normed field `𝕜`, this file
constructs the universal property (`TauCeti.bundleTensorLift`, `TauCeti.eq_bundleTensorLift_iff`,
`TauCeti.continuous_bundleTensorLift_iff`) into any normed-fibre (not necessarily finite-rank)
vector bundle, functoriality (`TauCeti.bundleTensorMap`, `TauCeti.bundleTensorCongrHomeomorph`),
symmetry and associativity homeomorphisms, and the dual-tensor-Hom isomorphism
(`TauCeti.bundleDualTensorHomHomeomorph`).

The constant-coordinate Hom-bundle continuity method and total-space homeomorphism arguments follow
Mathlib's Hom-bundle construction in `Mathlib.Topology.VectorBundle.Hom` by Floris van Doorn and
Heather Macbeth.

## References
* J. M. Lee, *Smooth Manifolds* (2nd ed.), Ch. 10; A. Hatcher, *Vector Bundles and K-Theory*, §1.1.
-/

public section
noncomputable section
open Bundle FiberBundle Set Topology
open scoped TensorProduct

namespace TauCeti

section NormedFiber
variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] {E₁ E₂ E₃ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [∀ x, AddCommGroup (E₃ x)] [∀ x, Module 𝕜 (E₃ x)] [∀ x, TopologicalSpace (E₃ x)]
  [∀ x, IsTopologicalAddGroup (E₃ x)] [∀ x, ContinuousSMul 𝕜 (E₃ x)]
section LiftFiber
variable [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]

end LiftFiber
section DualTensorHomFiber
variable [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x)]
  [∀ x, IsModuleTopology 𝕜 (StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x)]

end DualTensorHomFiber
end NormedFiber

section CommRingFiber
variable {𝕜 B : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] {E₁ E₁' E₂ E₂' E₃ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, AddCommGroup (E₁' x)]
  [∀ x, Module 𝕜 (E₁' x)] [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, AddCommGroup (E₂' x)] [∀ x, Module 𝕜 (E₂' x)] [∀ x, AddCommGroup (E₃ x)]
  [∀ x, Module 𝕜 (E₃ x)]
section MapFiber
variable [∀ x, TopologicalSpace (E₁ x)] [∀ x, TopologicalSpace (E₁' x)]
  [∀ x, TopologicalSpace (E₂ x)] [∀ x, TopologicalSpace (E₂' x)]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]
  [∀ x, TopologicalSpace (E₁' x ⊗[𝕜] E₂' x)] [∀ x, IsModuleTopology 𝕜 (E₁' x ⊗[𝕜] E₂' x)]
/-- Fibrewise tensor product of two families of continuous linear maps. -/
def bundleTensorMap (f : ∀ x, E₁ x →L[𝕜] E₁' x) (g : ∀ x, E₂ x →L[𝕜] E₂' x) (x : B) :
    E₁ x ⊗[𝕜] E₂ x →L[𝕜] E₁' x ⊗[𝕜] E₂' x :=
  ⟨_root_.TensorProduct.map (f x).toLinearMap (g x).toLinearMap,
    IsModuleTopology.continuous_of_linearMap _⟩
@[simp] theorem bundleTensorMap_tmul (f : ∀ x, E₁ x →L[𝕜] E₁' x) (g : ∀ x, E₂ x →L[𝕜] E₂' x)
    (x : B) (v : E₁ x) (w : E₂ x) :
    bundleTensorMap f g x (v ⊗ₜ[𝕜] w) = f x v ⊗ₜ[𝕜] g x w := by simp [bundleTensorMap]
variable (e₁ : ∀ x, E₁ x ≃L[𝕜] E₁' x) (e₂ : ∀ x, E₂ x ≃L[𝕜] E₂' x)
/-- Fibrewise continuous linear equivalence of tensor products induced by two families of
continuous linear equivalences. -/
def bundleTensorCongr (x : B) : (E₁ x ⊗[𝕜] E₂ x) ≃L[𝕜] (E₁' x ⊗[𝕜] E₂' x) :=
  (_root_.TensorProduct.congr (e₁ x).toLinearEquiv
    (e₂ x).toLinearEquiv).toContinuousLinearEquivOfIsModuleTopology

@[simp] theorem bundleTensorCongr_tmul (x : B) (v : E₁ x) (w : E₂ x) :
    bundleTensorCongr e₁ e₂ x (v ⊗ₜ[𝕜] w) = e₁ x v ⊗ₜ[𝕜] e₂ x w := by simp [bundleTensorCongr]

end MapFiber
section CommFiber
variable [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]
  [∀ x, TopologicalSpace (E₂ x ⊗[𝕜] E₁ x)] [∀ x, IsModuleTopology 𝕜 (E₂ x ⊗[𝕜] E₁ x)]
/-- Fibrewise symmetry `(E₁ x ⊗[𝕜] E₂ x) ≃L[𝕜] (E₂ x ⊗[𝕜] E₁ x)` under the module topology. -/
def bundleTensorCommEquiv (x : B) : (E₁ x ⊗[𝕜] E₂ x) ≃L[𝕜] (E₂ x ⊗[𝕜] E₁ x) :=
  (_root_.TensorProduct.comm 𝕜 (E₁ x) (E₂ x)).toContinuousLinearEquivOfIsModuleTopology
@[simp] theorem bundleTensorCommEquiv_tmul (x : B) (v : E₁ x) (w : E₂ x) :
    bundleTensorCommEquiv (E₁ := E₁) (E₂ := E₂) x (v ⊗ₜ[𝕜] w) = w ⊗ₜ[𝕜] v := by
  simp [bundleTensorCommEquiv]

end CommFiber
section AssocFiber
variable [∀ x, TopologicalSpace ((E₁ x ⊗[𝕜] E₂ x) ⊗[𝕜] E₃ x)]
  [∀ x, IsModuleTopology 𝕜 ((E₁ x ⊗[𝕜] E₂ x) ⊗[𝕜] E₃ x)]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] (E₂ x ⊗[𝕜] E₃ x))]
  [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] (E₂ x ⊗[𝕜] E₃ x))]

end AssocFiber
end CommRingFiber

section BundleOperations
variable {𝕜 B M F₁ : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [TopologicalSpace B] [TopologicalSpace M] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [FiniteDimensional 𝕜 F₁] {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁]
  [VectorBundle 𝕜 F₁ E₁] {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [FiniteDimensional 𝕜 F₂] {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
  [VectorBundle 𝕜 F₂ E₂]
local notation "PF₁F₂" => ProjectiveTensor 𝕜 F₁ F₂
local notation "TE₁E₂" => fun x : B ↦ E₁ x ⊗[𝕜] E₂ x

section LiftBundle
variable {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] {E₃ : B → Type*}
  [∀ x, AddCommGroup (E₃ x)] [∀ x, Module 𝕜 (E₃ x)] [∀ x, TopologicalSpace (E₃ x)]
  [∀ x, IsTopologicalAddGroup (E₃ x)] [∀ x, ContinuousSMul 𝕜 (E₃ x)]
  [TopologicalSpace (TotalSpace F₃ E₃)] [FiberBundle F₃ E₃] [VectorBundle 𝕜 F₃ E₃]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]

end LiftBundle

section MapBundle
variable {F₁' F₂' : Type*} [NormedAddCommGroup F₁'] [NormedSpace 𝕜 F₁'] [FiniteDimensional 𝕜 F₁']
  [NormedAddCommGroup F₂'] [NormedSpace 𝕜 F₂'] [FiniteDimensional 𝕜 F₂'] {E₁' E₂' : B → Type*}
  [∀ x, AddCommGroup (E₁' x)] [∀ x, Module 𝕜 (E₁' x)] [∀ x, TopologicalSpace (E₁' x)]
  [TopologicalSpace (TotalSpace F₁' E₁')] [FiberBundle F₁' E₁'] [VectorBundle 𝕜 F₁' E₁']
  [∀ x, AddCommGroup (E₂' x)] [∀ x, Module 𝕜 (E₂' x)] [∀ x, TopologicalSpace (E₂' x)]
  [TopologicalSpace (TotalSpace F₂' E₂')] [FiberBundle F₂' E₂'] [VectorBundle 𝕜 F₂' E₂']
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]
  [∀ x, TopologicalSpace (E₁' x ⊗[𝕜] E₂' x)] [∀ x, IsModuleTopology 𝕜 (E₁' x ⊗[𝕜] E₂' x)]
local notation "PF₁'F₂'" => ProjectiveTensor 𝕜 F₁' F₂'
local notation "TE₁'E₂'" => fun x : B ↦ E₁' x ⊗[𝕜] E₂' x

/-- In preferred frames at `a`, `bundleTensorMap f g` reads in coordinates as
`ProjectiveTensor.mapL` of the coordinate expressions of `f` and `g`. -/
theorem bundleTensorMap_inCoordinates (f : ∀ x, E₁ x →L[𝕜] E₁' x) (g : ∀ x, E₂ x →L[𝕜] E₂' x)
    (a x : B) (hx₁ : x ∈ (trivializationAt F₁ E₁ a).baseSet)
    (hx₁' : x ∈ (trivializationAt F₁' E₁' a).baseSet)
    (hx₂ : x ∈ (trivializationAt F₂ E₂ a).baseSet)
    (hx₂' : x ∈ (trivializationAt F₂' E₂' a).baseSet) :
    ContinuousLinearMap.inCoordinates PF₁F₂ TE₁E₂ PF₁'F₂' TE₁'E₂' a x a x (bundleTensorMap f g x) =
      ProjectiveTensor.mapL (ContinuousLinearMap.inCoordinates F₁ E₁ F₁' E₁' a x a x (f x))
        (ContinuousLinearMap.inCoordinates F₂ E₂ F₂' E₂' a x a x (g x)) := by
  refine ProjectiveTensor.continuousLinearMap_ext fun v w ↦ ?_
  have hx₁₂ : x ∈ (trivializationAt PF₁F₂ TE₁E₂ a).baseSet := by simpa using ⟨hx₁, hx₂⟩
  have hx₁₂' : x ∈ (trivializationAt PF₁'F₂' TE₁'E₂' a).baseSet := by simpa using ⟨hx₁', hx₂'⟩
  simp only [ProjectiveTensor.mapL_tmul, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  rw [Trivialization.symmL_apply (R := 𝕜) _ hx₁₂,
    tensorProduct_trivializationAt_symm_apply_tmul hx₁ hx₂]
  simp [bundleTensorMap_tmul, Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hx₁₂',
    tensorProduct_trivializationAt_apply, hx₁, hx₁', hx₂, hx₂']

/-- Along a base map `b : M → B` continuous within `s` at `x₀`, the coordinate expression of
`bundleTensorMap f g (b m)` centred at `b x₀` agrees eventually on `𝓝[s] x₀` with
`ProjectiveTensor.mapLBilinear` applied to the coordinate expressions of `f` and `g`. -/
theorem bundleTensorMap_inCoordinates_eventuallyEq {b : M → B}
    (f : ∀ x, E₁ x →L[𝕜] E₁' x) (g : ∀ x, E₂ x →L[𝕜] E₂' x) {s : Set M} {x₀ : M}
    (hb : ContinuousWithinAt b s x₀) :
    (fun m ↦ ContinuousLinearMap.inCoordinates PF₁F₂ TE₁E₂ PF₁'F₂' TE₁'E₂'
      (b x₀) (b m) (b x₀) (b m) (bundleTensorMap f g (b m))) =ᶠ[𝓝[s] x₀]
      fun m ↦ ProjectiveTensor.mapLBilinear 𝕜 F₁ F₁' F₂ F₂'
        (ContinuousLinearMap.inCoordinates F₁ E₁ F₁' E₁' (b x₀) (b m) (b x₀) (b m) (f (b m)))
        (ContinuousLinearMap.inCoordinates F₂ E₂ F₂' E₂' (b x₀) (b m) (b x₀) (b m) (g (b m))) := by
  filter_upwards [hb.preimage_mem_nhdsWithin <| Filter.inter_mem
    (Filter.inter_mem
      ((trivializationAt F₁ E₁ (b x₀)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ..))
      ((trivializationAt F₁' E₁' (b x₀)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ..)))
    (Filter.inter_mem
      ((trivializationAt F₂ E₂ (b x₀)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ..))
      ((trivializationAt F₂' E₂' (b x₀)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ..)))]
    with m hm
  exact (bundleTensorMap_inCoordinates f g (b x₀) (b m) hm.1.1 hm.1.2 hm.2.1 hm.2.2).trans
    (ProjectiveTensor.mapLBilinear_apply _ _).symm

variable [∀ x, IsTopologicalAddGroup (E₁' x)] [∀ x, ContinuousSMul 𝕜 (E₁' x)]
  [∀ x, IsTopologicalAddGroup (E₂' x)] [∀ x, ContinuousSMul 𝕜 (E₂' x)]
local notation "LE₁" => fun y : B ↦ E₁ y →L[𝕜] E₁' y
local notation "LE₂" => fun y : B ↦ E₂ y →L[𝕜] E₂' y

/-- If two Hom-bundle sections `f` and `g` along `b` are continuous within `s` at `x₀`, so is their
fibrewise tensor product `bundleTensorMap f g`. -/
theorem continuousWithinAt_bundleTensorMap {b : M → B}
    {f : ∀ x, E₁ x →L[𝕜] E₁' x} {g : ∀ x, E₂ x →L[𝕜] E₂' x} {s : Set M} {x₀ : M}
    (hf : ContinuousWithinAt (fun m ↦ TotalSpace.mk' (F₁ →L[𝕜] F₁') (E := LE₁) (b m) (f (b m)))
      s x₀)
    (hg : ContinuousWithinAt (fun m ↦ TotalSpace.mk' (F₂ →L[𝕜] F₂') (E := LE₂) (b m) (g (b m)))
      s x₀) :
    ContinuousWithinAt (fun m ↦ TotalSpace.mk' (PF₁F₂ →L[𝕜] PF₁'F₂')
      (E := fun y ↦ TE₁E₂ y →L[𝕜] TE₁'E₂' y) (b m) (bundleTensorMap f g (b m))) s x₀ := by
  simp only [continuousWithinAt_hom_bundle] at hf hg ⊢
  let M' := ProjectiveTensor.mapLBilinear 𝕜 F₁ F₁' F₂ F₂'
  refine ⟨hf.1, ((M'.continuous.continuousAt.comp_continuousWithinAt hf.2).clm_apply
    hg.2).congr_of_eventuallyEq_insert ?_⟩
  exact bundleTensorMap_inCoordinates_eventuallyEq (F₁ := F₁) (F₁' := F₁') (F₂ := F₂) (F₂' := F₂')
    f g hf.1.insert

/-- The fibrewise tensor product `bundleTensorMap f g` of two continuous Hom-bundle sections is a
continuous Hom-bundle section. -/
theorem continuous_bundleTensorMap {f : ∀ x, E₁ x →L[𝕜] E₁' x} {g : ∀ x, E₂ x →L[𝕜] E₂' x}
    (hf : Continuous (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₁') (E := LE₁) x (f x)))
    (hg : Continuous (fun x ↦ TotalSpace.mk' (F₂ →L[𝕜] F₂') (E := LE₂) x (g x))) :
    Continuous (fun x ↦ TotalSpace.mk' (PF₁F₂ →L[𝕜] PF₁'F₂')
      (E := fun y ↦ TE₁E₂ y →L[𝕜] TE₁'E₂' y) x (bundleTensorMap f g x)) :=
  continuous_iff_continuousAt.2 fun _ ↦ (continuousWithinAt_univ _ _).1 <|
    continuousWithinAt_bundleTensorMap (b := id)
      hf.continuousAt.continuousWithinAt hg.continuousAt.continuousWithinAt

variable (e₁ : ∀ x, E₁ x ≃L[𝕜] E₁' x) (e₂ : ∀ x, E₂ x ≃L[𝕜] E₂' x)
  (he₁ : Continuous (fun p : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₁' p.proj (e₁ p.proj p.snd)))
  (he₂ : Continuous (fun p : TotalSpace F₂ E₂ ↦ TotalSpace.mk' F₂' p.proj (e₂ p.proj p.snd)))

end MapBundle

section CommBundle
variable [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]
  [∀ x, TopologicalSpace (E₂ x ⊗[𝕜] E₁ x)] [∀ x, IsModuleTopology 𝕜 (E₂ x ⊗[𝕜] E₁ x)]

end CommBundle

section AssocBundle
variable {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] [FiniteDimensional 𝕜 F₃]
  {E₃ : B → Type*} [∀ x, AddCommGroup (E₃ x)] [∀ x, Module 𝕜 (E₃ x)] [∀ x, TopologicalSpace (E₃ x)]
  [TopologicalSpace (TotalSpace F₃ E₃)] [FiberBundle F₃ E₃] [VectorBundle 𝕜 F₃ E₃]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] E₂ x)] [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] E₂ x)]
  [∀ x, TopologicalSpace (E₂ x ⊗[𝕜] E₃ x)] [∀ x, IsModuleTopology 𝕜 (E₂ x ⊗[𝕜] E₃ x)]
  [∀ x, TopologicalSpace ((E₁ x ⊗[𝕜] E₂ x) ⊗[𝕜] E₃ x)]
  [∀ x, IsModuleTopology 𝕜 ((E₁ x ⊗[𝕜] E₂ x) ⊗[𝕜] E₃ x)]
  [∀ x, TopologicalSpace (E₁ x ⊗[𝕜] (E₂ x ⊗[𝕜] E₃ x))]
  [∀ x, IsModuleTopology 𝕜 (E₁ x ⊗[𝕜] (E₂ x ⊗[𝕜] E₃ x))]

end AssocBundle

section DualTensorHomBundle
variable [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x)]
  [∀ x, IsModuleTopology 𝕜 (StrongDual 𝕜 (E₁ x) ⊗[𝕜] E₂ x)]

end DualTensorHomBundle
end BundleOperations
end TauCeti
end
