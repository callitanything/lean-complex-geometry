module

public import ComplexGeometry.LineBundle.Bundle
public import ComplexGeometry.LineBundle.Section.Operations
public import TauCeti.Topology.VectorBundle.TensorProduct.Basic

/-!
# Tensoring the bundles of line cocycles

Identify the glued bundle of the product cocycle with the tensor
product of the two glued bundles in the preferred frames.
-/

@[expose] public noncomputable section

open Bundle FiberBundle TauCeti Filter Module Topology
open scoped Manifold ContDiff TensorProduct

namespace ComplexGeometry.LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] (L : LineCocycle E M ι)
  (K : LineCocycle E M κ)

variable [∀ x : M, TopologicalSpace (L.bundleCore.Fiber x ⊗[ℂ] K.bundleCore.Fiber x)]
  [∀ x : M, IsModuleTopology ℂ (L.bundleCore.Fiber x ⊗[ℂ] K.bundleCore.Fiber x)]

local notation "V" => L.bundleCore.Fiber
local notation "W" => K.bundleCore.Fiber
local notation "U" => VectorBundleCore.Fiber (bundleCore (tensor L K))
local notation "P" => ProjectiveTensor ℂ ℂ ℂ
local notation "T" => fun x : M ↦ V x ⊗[ℂ] W x

/-- Canonical identification on each fiber. -/
def tensorBundleEquiv (x : M) : U x ≃L[ℂ] V x ⊗[ℂ] W x :=
  letI : IsModuleTopology ℂ (U x) := inferInstanceAs (IsModuleTopology ℂ ℂ)
  let e : U x ≃ₗ[ℂ] V x ⊗[ℂ] W x := (TensorProduct.lid ℂ ℂ).symm
  e.toContinuousLinearEquivOfIsModuleTopology

theorem tensorBundleEquiv_apply (x : M) (a : ℂ) :
    L.tensorBundleEquiv K x a = (1 : ℂ) ⊗ₜ[ℂ] (a : ℂ) := by
  have : IsModuleTopology ℂ (U x) := inferInstanceAs (IsModuleTopology ℂ ℂ)
  erw [tensorBundleEquiv, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology]
  exact TensorProduct.lid_symm_apply (R := ℂ) a

theorem tensorBundleEquiv_symm_tmul (x : M) (a b : ℂ) :
    (L.tensorBundleEquiv K x).symm (a ⊗ₜ[ℂ] b) = (a : ℂ) * (b : ℂ) := by
  erw [ContinuousLinearEquiv.symm_apply_eq]
  have : IsModuleTopology ℂ (U x) := inferInstanceAs (IsModuleTopology ℂ ℂ)
  erw [tensorBundleEquiv, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology]
  exact ((TensorProduct.lid ℂ ℂ).eq_symm_apply.mpr (TensorProduct.lid_tmul (R := ℂ) b a))

/-- Multiplication identifies the model tensor product with the complex line. -/
def modelTensorEquiv : ℂ ≃L[ℂ] ProjectiveTensor ℂ ℂ ℂ :=
  letI : IsModuleTopology ℂ P := isModuleTopologyOfFiniteDimensional
  ((TensorProduct.lid ℂ ℂ).symm.trans
    (ProjectiveTensor.linearEquiv ℂ ℂ ℂ).symm).toContinuousLinearEquivOfIsModuleTopology

theorem modelTensorEquiv_mul (a b : ℂ) :
    modelTensorEquiv (a * b) = ⟨a ⊗ₜ[ℂ] b⟩ := by
  have h : (TensorProduct.lid ℂ ℂ).symm (a * b) = a ⊗ₜ[ℂ] b :=
    (TensorProduct.lid ℂ ℂ).symm_apply_eq.mpr (TensorProduct.lid_tmul (R := ℂ) b a).symm
  have : IsModuleTopology ℂ P := isModuleTopologyOfFiniteDimensional
  erw [modelTensorEquiv, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology,
    LinearEquiv.trans_apply, h, ProjectiveTensor.linearEquiv_symm_apply]

end ComplexGeometry.LineCocycle
