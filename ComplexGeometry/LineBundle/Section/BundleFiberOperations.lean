module
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.Dual.Defs
public import ComplexGeometry.LineBundle.Morphism.Basic
public import ComplexGeometry.LineBundle.Bundle
public import ComplexGeometry.LineBundle.Section.OfBundle

/-!
# Fiber operations and preferred coordinates

For holomorphic complex line bundles, the algebraic tensor product of two
fibers identifies with the fiber of the cocycle tensor. The algebraic dual
of a fiber identifies with the fiber of the cocycle hom into the trivial line.
The maps are complex-linear and their formulas use the preferred frames.
The models, base, and fibers may lie in arbitrary universes. No additional
structure on tensor or dual total spaces is assumed.
-/

open ComplexGeometry Bundle TensorProduct
open scoped Manifold ContDiff Bundle TensorProduct
public noncomputable section
namespace ComplexGeometry.LineCocycle

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  (V : M → Type*) (W : M → Type*)
  [TopologicalSpace (TotalSpace ℂ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ,E)]
  [TopologicalSpace (TotalSpace ℂ W)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)] [FiberBundle ℂ W] [VectorBundle ℂ ℂ W]
  [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ,E)]

/-- Identify the tensor of two fibers with the fiber of the cocycle tensor. -/
@[expose] def bundleTensorFiberEquiv (x : M) : V x ⊗[ℂ] W x ≃ₗ[ℂ]
    ((ofBundle E V).tensor (ofBundle E W)).bundleCore.Fiber x :=
  (TensorProduct.congr (bundleCoord V x) (bundleCoord W x)).trans (TensorProduct.lid ℂ ℂ)

/-- A pure tensor maps to the product of the preferred coordinates. -/
theorem bundleTensorFiberEquiv_tmul (x : M) (v : V x) (w : W x) :
    bundleTensorFiberEquiv E V W x (v ⊗ₜ[ℂ] w) = bundleCoord V x v * bundleCoord W x w := by
  change TensorProduct.lid ℂ ℂ
    (TensorProduct.congr (bundleCoord V x) (bundleCoord W x) (v ⊗ₜ[ℂ] w)) = _
  rw [TensorProduct.congr_tmul, TensorProduct.lid_tmul]
  rfl

/-- Identify the dual of a fiber with the fiber of the cocycle dual. -/
@[expose] def bundleDualFiberEquiv (x : M) : Module.Dual ℂ (V x) ≃ₗ[ℂ]
    ((ofBundle E V).homLine (trivial E M)).bundleCore.Fiber x :=
  (bundleCoord V x).symm.dualMap.trans (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ)

/-- The dual coordinate is evaluation on the preferred unit vector. -/
theorem bundleDualFiberEquiv_apply (x : M) (φ : Module.Dual ℂ (V x)) :
    bundleDualFiberEquiv E V x φ = φ ((bundleCoord V x).symm 1) := by rfl

/-- The dual coordinate and preferred coordinate recover the evaluation. -/
theorem bundleDualFiberEquiv_evaluate (x : M) (φ : Module.Dual ℂ (V x)) (v : V x) :
    φ v = bundleCoord V x v • bundleDualFiberEquiv E V x φ := by
  rw [bundleDualFiberEquiv_apply]
  have hv : v = (bundleCoord V x v) • (bundleCoord V x).symm 1 := by
    apply (bundleCoord V x).injective
    simp
  conv_lhs => rw [hv, map_smul]
  rfl

end ComplexGeometry.LineCocycle
