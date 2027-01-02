module

import ComplexGeometry.LineBundle.Tensor.Continuity
public import ComplexGeometry.LineBundle.Euler.LineEulerClass
public import ComplexGeometry.LineBundle.Section.Operations

/-!
# Euler class of the tensor product bundle of two line cocycles
-/

public section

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

theorem eulerClass_tensor_eq_firstChernClass :
    (L.tensor K).eulerClass = firstChernClass P T := by
  rw [eulerClass_eq_firstChernClass]
  exact firstChernClass_eq_of_fiberwise (φ := L.tensorBundleEquiv K)
    (L.continuous_tensorBundleEquiv K)

end ComplexGeometry.LineCocycle
