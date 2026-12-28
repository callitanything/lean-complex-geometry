/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/TensorProduct/FiniteDimension.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.Normed.Group.ControlledClosure
public import Mathlib.Analysis.Normed.Group.HomCompletion
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.Analysis.Normed.Group.BallSphere
public import TauCeti.Analysis.Normed.Module.TensorProduct.Map
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.Normed.Operator.LinearIsometry

/-!
# Finite-dimensional normed tensor products and dual-tensor operator equivalences

Over a complete nontrivially normed field `𝕜`, finite dimensionality of `E` makes
`TensorProduct.contractStrongDual 𝕜 E F` a linear equivalence onto `StrongDual 𝕜 E →L[𝕜] F`
(`TensorProduct.contractStrongDualEquiv`), so both the injective and projective tensor seminorms on
`E ⊗[𝕜] F` are definite norms, and `TauCeti.ProjectiveTensor.toOperator 𝕜 E F` upgrades to a
continuous linear equivalence `TauCeti.ProjectiveTensor.toOperatorEquiv`.

When `E` and `F` are both finite-dimensional, the projective tensor product `E* ⊗ F` is the dual
of `E ⊗ F*`: the pairing `⟨φ ⊗ w, v ⊗ ℓ⟩ = φ v * ℓ w` is a continuous linear equivalence
(`TauCeti.ProjectiveTensor.dualTensorEquivDualTensorDual`).

Bases `b` of `E` and `c` of `F` give the basis `b i ⊗ c j` of `ProjectiveTensor 𝕜 E F`
(`TauCeti.ProjectiveTensor.basis`).

## References

* R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer, 2002, §§2.1, 3.1.
* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967, §43.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

section SeminormedRight

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

variable (𝕜 E F) in
/-- When `E` is finite-dimensional over a complete nontrivially normed field `𝕜`, the contraction
`contractStrongDual 𝕜 E F` is a linear equivalence `E ⊗[𝕜] F ≃ₗ[𝕜] StrongDual 𝕜 E →L[𝕜] F`,
with no finite-dimensionality assumption on `F`. -/
noncomputable def contractStrongDualEquiv : E ⊗[𝕜] F ≃ₗ[𝕜] StrongDual 𝕜 E →L[𝕜] F :=
  let c : Module.Dual 𝕜 E ≃ₗ[𝕜] StrongDual 𝕜 E := LinearMap.toContinuousLinearMap
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 E) := LinearEquiv.finiteDimensional c
  let evalStrong : E ≃ₗ[𝕜] Module.Dual 𝕜 (StrongDual 𝕜 E) :=
    (Module.evalEquiv 𝕜 E).trans (c.arrowCongr (LinearEquiv.refl 𝕜 𝕜))
  (TensorProduct.congr evalStrong (LinearEquiv.refl 𝕜 F)).trans <|
    (dualTensorHomEquiv 𝕜 (StrongDual 𝕜 E) F).trans LinearMap.toContinuousLinearMap

@[simp] theorem contractStrongDualEquiv_toLinearMap :
    (contractStrongDualEquiv 𝕜 E F).toLinearMap = contractStrongDual 𝕜 E F := by
  refine TensorProduct.ext' fun x y ↦ ?_; ext f
  simp [contractStrongDualEquiv, LinearEquiv.arrowCongr_apply]

/-- When `E` is finite-dimensional over a complete nontrivially normed field `𝕜`,
`contractStrongDual 𝕜 E F` is bijective. -/
theorem contractStrongDual_bijective_of_finiteDimensional :
    Function.Bijective (contractStrongDual 𝕜 E F) :=
  contractStrongDualEquiv_toLinearMap (𝕜 := 𝕜) (E := E) (F := F) ▸
    (contractStrongDualEquiv 𝕜 E F).bijective

end SeminormedRight

section Normed

variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- When `E` is finite-dimensional over a complete nontrivially normed field `𝕜`, the injective
tensor seminorm on `E ⊗[𝕜] F` vanishes only at `0`. -/
theorem injectiveSeminorm_eq_zero_iff_of_finiteDimensional_left [FiniteDimensional 𝕜 E]
    {u : E ⊗[𝕜] F} : injectiveSeminorm 𝕜 E F u = 0 ↔ u = 0 := by
  rw [injectiveSeminorm_apply, ContinuousLinearMap.opNorm_zero_iff]
  exact LinearMap.map_eq_zero_iff _
    (contractStrongDual_bijective_of_finiteDimensional (𝕜 := 𝕜) (E := E) (F := F)).injective

/-- When `E` is finite-dimensional over a complete nontrivially normed field `𝕜`, the projective
tensor seminorm on `E ⊗[𝕜] F` vanishes only at `0`. -/
theorem projectiveSeminorm_eq_zero_iff_of_finiteDimensional_left [FiniteDimensional 𝕜 E]
    {u : E ⊗[𝕜] F} : projectiveSeminorm 𝕜 E F u = 0 ↔ u = 0 :=
  ⟨fun hu ↦ injectiveSeminorm_eq_zero_iff_of_finiteDimensional_left.1 <|
    le_antisymm ((injectiveSeminorm_le_projectiveSeminorm u).trans_eq hu) (apply_nonneg _ u),
    fun hu ↦ by simp [hu]⟩

end Normed

end TensorProduct

namespace TauCeti

/-- The projective tensor product of finitely generated seminormed `𝕜`-modules is finitely
generated. -/
instance ProjectiveTensor.instModuleFinite {𝕜 E F : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Module.Finite 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [Module.Finite 𝕜 F] :
    Module.Finite 𝕜 (ProjectiveTensor 𝕜 E F) :=
  Module.Finite.equiv (ProjectiveTensor.linearEquiv 𝕜 E F).symm

section Basis

variable {𝕜 E F ι κ : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

end Basis

section NormedFiniteDimensional

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- When `E` is finite-dimensional over a complete nontrivially normed field `𝕜`, the projective
tensor seminorm on `ProjectiveTensor 𝕜 E F` is definite, giving a `NormedAddCommGroup` structure. -/
noncomputable instance ProjectiveTensor.instNormedAddCommGroupOfFiniteDimensionalLeft
    [FiniteDimensional 𝕜 E] : NormedAddCommGroup (ProjectiveTensor 𝕜 E F) :=
  NormedAddCommGroup.ofSeparation fun _ hu ↦
    (ProjectiveTensor.linearEquiv 𝕜 E F).map_eq_zero_iff.1 <|
      TensorProduct.projectiveSeminorm_eq_zero_iff_of_finiteDimensional_left.1 hu

end NormedFiniteDimensional

namespace ProjectiveTensor

section ToOperatorEquiv

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

end ToOperatorEquiv

section DualTensorEquiv

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

variable {𝕜 E F}

end DualTensorEquiv

end ProjectiveTensor

end TauCeti
