/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/TensorProduct/InjectiveSeminorm.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.Normed.Module.TensorProduct.ProjectiveSeminorm

/-!
# The injective seminorm on a binary tensor product

A tensor `u : E ⊗[𝕜] F` defines a bounded operator `StrongDual 𝕜 E →L[𝕜] F`, sending `f` to
`∑ i, f (x i) • y i` for any decomposition `u = ∑ i, x i ⊗ₜ y i`. The injective seminorm of `u`
is the operator norm of this map. Over `ℝ` and `ℂ` it is the supremum of
`‖∑ i, f (x i) * g (y i)‖` over continuous linear functionals `f` on `E` and `g` on `F` of norm
at most one, which is the classical definition of the injective norm.

This file proves that the injective seminorm is bounded by the projective seminorm. Over `ℝ`
and `ℂ`, both agree with `‖x‖ * ‖y‖` on a pure tensor `x ⊗ₜ y` and are norms when `E` and `F`
are normed spaces. Definiteness follows, via Hahn–Banach, from the injectivity of the map from
tensors to operators on the dual.

The type `TauCeti.InjectiveTensor 𝕜 E F` is a copy of `E ⊗[𝕜] F` carrying the injective
seminorm, and the identity of the underlying tensors is a contraction from
`TauCeti.ProjectiveTensor 𝕜 E F` to it.

Mathlib's `PiTensorProduct.injectiveSeminorm` is a different seminorm on finite
families of factors, defined by duality against all normed target spaces rather than against the
scalar field; it is not the classical injective norm used here.

## Main definitions

* `TensorProduct.contractStrongDual 𝕜 E F`: the bounded operator on the dual of `E` induced by
  a tensor.
* `TensorProduct.injectiveSeminorm 𝕜 E F`: the injective seminorm on `E ⊗[𝕜] F`.
* `TauCeti.InjectiveTensor 𝕜 E F`: the algebraic tensor product with the injective seminorm.
* `TauCeti.ProjectiveTensor.toInjectiveTensor`: the contraction from the projective to the
  injective tensor product.

## Main results

* `TensorProduct.injectiveSeminorm_le_projectiveSeminorm`: `ε ≤ π`.
* `TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one`: the classical
  description of the injective seminorm over `ℝ` and `ℂ`.
* `TensorProduct.injectiveSeminorm_le_iff_forall_norm_contractStrongDual_le`: over `ℝ` and `ℂ`,
  the injective seminorm is the supremum of `‖contractStrongDual 𝕜 E F u f‖` over the closed unit
  ball of the dual of `E`.
* `TensorProduct.injectiveSeminorm_tmul` and
  `TensorProduct.projectiveSeminorm_tmul`: both seminorms are cross norms.
* `TensorProduct.injectiveSeminorm_eq_norm_lid`: on `𝕜 ⊗[𝕜] E`, the injective seminorm is the
  norm of the image in `E`, over any nontrivially normed field.
* `TensorProduct.injectiveSeminorm_comm` and `TensorProduct.injectiveSeminorm_eq_norm_rid`: over
  `ℝ` and `ℂ`, the injective seminorm is preserved by `TensorProduct.comm`, and on `E ⊗[𝕜] 𝕜` it
  is the norm of the image in `E`.
* `TensorProduct.contractStrongDual_injective`: over `ℝ` and `ℂ`, a tensor is determined by the
  operator it induces on the dual of a normed left factor.
* `TensorProduct.injectiveSeminorm_eq_zero_iff` and
  `TensorProduct.projectiveSeminorm_eq_zero_iff`: both seminorms are definite.

## References

* R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer, 2002, §§2.1, 3.1.
-/

public section

open scoped TensorProduct

namespace TensorProduct

section NontriviallyNormedField

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The bounded operator `StrongDual 𝕜 E →L[𝕜] F` induced by a tensor in `E ⊗[𝕜] F`: the pure
tensor `x ⊗ₜ y` gives `f ↦ f x • y`. -/
noncomputable def contractStrongDual : E ⊗[𝕜] F →ₗ[𝕜] StrongDual 𝕜 E →L[𝕜] F :=
  _root_.TensorProduct.lift
    (LinearMap.mk₂ 𝕜 (fun x y ↦ (NormedSpace.inclusionInDoubleDual 𝕜 E x).smulRight y)
      (fun _ _ _ ↦ by ext; simp [add_smul]) (fun _ _ _ ↦ by ext; simp [mul_smul])
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp [smul_smul, mul_comm]))

variable {𝕜 E F}

/-- The operator induced by `x ⊗ₜ y` sends `f` to `f x • y`. -/
@[simp]
theorem contractStrongDual_tmul (x : E) (y : F) (f : StrongDual 𝕜 E) :
    contractStrongDual 𝕜 E F (x ⊗ₜ y) f = f x • y := by
  simp [contractStrongDual]

variable (𝕜 E F) in
/-- The **injective seminorm** on `E ⊗[𝕜] F`: the operator norm of the operator on the dual of
`E` induced by a tensor. Over `ℝ` and `ℂ` it is the supremum of `‖∑ i, f (x i) * g (y i)‖` over
continuous linear functionals `f` and `g` of norm at most one, for any decomposition
`u = ∑ i, x i ⊗ₜ y i`; see `injectiveSeminorm_le_iff_forall_norm_le_one`. -/
noncomputable def injectiveSeminorm : Seminorm 𝕜 (E ⊗[𝕜] F) :=
  (normSeminorm 𝕜 (StrongDual 𝕜 E →L[𝕜] F)).comp (contractStrongDual 𝕜 E F)

/-- The injective seminorm is the operator norm of the induced operator on the dual. -/
theorem injectiveSeminorm_apply (u : E ⊗[𝕜] F) :
    injectiveSeminorm 𝕜 E F u = ‖contractStrongDual 𝕜 E F u‖ :=
  (rfl)

/-- On a pure tensor `x ⊗ₜ y`, the injective seminorm is the norm of `x` in the double dual
times the norm of `y`. -/
private theorem injectiveSeminorm_tmul_eq (x : E) (y : F) :
    injectiveSeminorm 𝕜 E F (x ⊗ₜ y) = ‖NormedSpace.inclusionInDoubleDual 𝕜 E x‖ * ‖y‖ := by
  rw [injectiveSeminorm_apply]
  have h : contractStrongDual 𝕜 E F (x ⊗ₜ y) =
      ContinuousLinearMap.smulRight (NormedSpace.inclusionInDoubleDual 𝕜 E x) y := by
    ext f
    simp only [contractStrongDual_tmul, ContinuousLinearMap.smulRight_apply, NormedSpace.dual_def]
  rw [h, ContinuousLinearMap.norm_smulRight_apply]

/-- The injective seminorm of a pure tensor is at most the product of the norms. -/
theorem injectiveSeminorm_tmul_le (x : E) (y : F) :
    injectiveSeminorm 𝕜 E F (x ⊗ₜ y) ≤ ‖x‖ * ‖y‖ := by
  rw [injectiveSeminorm_tmul_eq]
  gcongr
  exact NormedSpace.double_dual_bound 𝕜 E x

/-- The injective seminorm is bounded by the projective seminorm. -/
theorem injectiveSeminorm_le_projectiveSeminorm :
    injectiveSeminorm 𝕜 E F ≤ projectiveSeminorm 𝕜 E F :=
  le_projectiveSeminorm injectiveSeminorm_tmul_le

end NontriviallyNormedField

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜]

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F]
  [NormedSpace 𝕜 F]

end Seminormed

section Normed

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

end Normed

end RCLike

end TensorProduct

namespace TauCeti

section InjectiveTensor

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace InjectiveTensor

variable {𝕜 E F}

end InjectiveTensor

variable {𝕜 E F}

end InjectiveTensor

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

end RCLike

section RCLikeSeminormed

variable {𝕜 E F : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

end RCLikeSeminormed

end TauCeti
