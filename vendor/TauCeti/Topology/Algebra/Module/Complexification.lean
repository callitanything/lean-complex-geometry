/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/Complexification.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
import Mathlib.Topology.Algebra.Module.Star
public import TauCeti.Analysis.Normed.Module.Complexification
public import TauCeti.LinearAlgebra.Complex.Conjugation
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.LocalRing.Module

/-!
# The complexification topology on `ℂ ⊗[ℝ] W`

For a real vector space `W`, `ℂ ⊗[ℝ] W` splits via `TauCeti.realPart` and `TauCeti.imaginaryPart`,
while on a real seminormed space `X`, `TauCeti.Complexification X` carries the Taylor seminorm
(`TauCeti.Complexification.instSeminormedAddCommGroup`) and is real-linearly homeomorphic to
`X × X` via `TauCeti.Complexification.equivProd`. This file equips `ℂ ⊗[ℝ] W` with the product
topology induced along `(realPart W, imaginaryPart W)` (`TauCeti.complexificationTopology`, scoped
in `TauCeti.Complexification`, with mixin `TauCeti.IsComplexificationTopology`). Over
finite-dimensional Hausdorff real topological vector spaces, every Hausdorff topological `ℝ`-module
topology on `ℂ ⊗[ℝ] W` satisfies `IsComplexificationTopology W`
(`TauCeti.IsComplexificationTopology.of_finiteDimensional`). We also provide
`TauCeti.complexificationEquivProd`, `TauCeti.tensorContinuousLinearEquivComplexification`,
`TauCeti.tmulConjCLE`, `TauCeti.tmulConjCLM`, `ContinuousLinearMap.baseChangeComplex`,
`ContinuousLinearEquiv.baseChangeComplex`, and the continuous complex-linear extension
`ContinuousLinearMap.liftBaseChangeComplex`. For the native compact-convergence duals,
`TauCeti.complexificationCompactDualEquiv` identifies the complexification of the real dual with
the complex dual of the complexification, continuously in both directions. It intertwines
`TauCeti.tmulConj` on the coefficient tensor with
`TauCeti.compactDualConjCLE`; `TauCeti.compactDualRealPointsCLE` identifies the real dual with
the real points (`TauCeti.realPoints`) of that conjugation. These comparisons are natural under
real continuous-linear precomposition and need
no norm, finite-dimensionality or completeness hypothesis on the source. For a finite-dimensional
source with maximal totally real image, we also provide the continuous complex-linear equivalence
`ContinuousLinearMap.complexificationEquivOfIsMaximalTotallyReal`.
The intrinsic `TauCeti.homComplexificationLinearEquiv` compares complexification of real
continuous Hom with complex Hom between complexifications, without bundle frames or norms; on
underlying linear maps it is the canonical map `LinearMap.tensorProduct`
(`TauCeti.coe_homComplexificationLinearEquiv_apply`), and transported along
`TauCeti.tensorEquivComplexification` it is `TauCeti.Complexification.linearMapEquiv`
(`TauCeti.arrowCongr_homComplexificationLinearEquiv_apply`).

## References

* G. A. Muñoz, Y. Sarantopoulos, A. Tonge, *Complexifications of real Banach spaces,
  polynomials and multilinear maps*, Studia Math. 134 (1999), 1–33.
* D. Huybrechts, *Complex Geometry: An Introduction*, Springer (2005), §1.2.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

/-! ### The complexification topology on `ℂ ⊗[ℝ] W` -/

section Topology

/-- The product topology on `ℂ ⊗[ℝ] W` induced from `W × W` along
`u ↦ (realPart W u, imaginaryPart W u)`. Registered as an instance in the
`TauCeti.Complexification` scope to avoid diamonds with inner-product tensor norms on `ℂ ⊗[ℝ] W`. -/
@[instance_reducible]
def complexificationTopology (W : Type*) [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] :
    TopologicalSpace (ℂ ⊗[ℝ] W) :=
  TopologicalSpace.induced (fun u ↦ (realPart W u, imaginaryPart W u)) instTopologicalSpaceProd

scoped[TauCeti.Complexification] attribute [instance] TauCeti.complexificationTopology

/-- Mixin asserting that the topology on `ℂ ⊗[ℝ] W` is induced from `W × W` by the real and
imaginary part projections `(realPart W, imaginaryPart W)`. -/
class IsComplexificationTopology (W : Type*) [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [τ : TopologicalSpace (ℂ ⊗[ℝ] W)] : Prop where
  /-- Prefer `TauCeti.eq_complexificationTopology` over this field. -/
  eq_complexificationTopology' : τ = complexificationTopology W

/-- Under `IsComplexificationTopology W`, the topology on `ℂ ⊗[ℝ] W` equals
`complexificationTopology W`. -/
theorem eq_complexificationTopology (W : Type*) [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [τ : TopologicalSpace (ℂ ⊗[ℝ] W)] [IsComplexificationTopology W] :
    τ = complexificationTopology W :=
  IsComplexificationTopology.eq_complexificationTopology' (W := W)

/-- Low-priority instance recognizing `complexificationTopology W` as an
`IsComplexificationTopology W`, matching `IsModuleTopology`. -/
instance (priority := low) instIsComplexificationTopology {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] : letI := complexificationTopology W; IsComplexificationTopology W :=
  letI := complexificationTopology W; ⟨rfl⟩

section InducedAPI

variable (W : Type*) [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [TopologicalSpace (ℂ ⊗[ℝ] W)] [IsComplexificationTopology W]

/-- The real/imaginary coordinate map `ℂ ⊗[ℝ] W → W × W` is inducing. -/
theorem isInducing_realPart_prod_imaginaryPart :
    Topology.IsInducing (fun u : ℂ ⊗[ℝ] W ↦ (realPart W u, imaginaryPart W u)) :=
  ⟨eq_complexificationTopology W⟩

variable {W} in
/-- Continuity into `ℂ ⊗[ℝ] W` is continuity of the real and imaginary parts. -/
theorem continuous_complexification_iff {X : Type*} [TopologicalSpace X] {f : X → ℂ ⊗[ℝ] W} :
    Continuous f ↔
      Continuous (fun x ↦ realPart W (f x)) ∧ Continuous (fun x ↦ imaginaryPart W (f x)) := by
  rw [(isInducing_realPart_prod_imaginaryPart W).continuous_iff, Function.comp_def,
    continuous_prodMk]

/-- The real continuous linear equivalence `ℂ ⊗[ℝ] W ≃L[ℝ] W × W` given by
`(realPart, imaginaryPart)` and its inverse `(v, w) ↦ 1 ⊗ₜ v + I ⊗ₜ w`. -/
def complexificationEquivProd : ℂ ⊗[ℝ] W ≃L[ℝ] W × W where
  toLinearEquiv := complexificationLinearEquivProd W
  continuous_toFun := (isInducing_realPart_prod_imaginaryPart W).continuous.congr
    fun _ ↦ (complexificationLinearEquivProd_apply _).symm
  continuous_invFun := continuous_complexification_iff.mpr
    ⟨by simpa [complexificationLinearEquivProd_symm_apply] using continuous_fst,
      by simpa [complexificationLinearEquivProd_symm_apply] using continuous_snd⟩

variable {W}

@[simp] theorem complexificationEquivProd_apply (u : ℂ ⊗[ℝ] W) :
    complexificationEquivProd W u = (realPart W u, imaginaryPart W u) :=
  complexificationLinearEquivProd_apply u

end InducedAPI

section
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace (ℂ ⊗[ℝ] X)] [IsComplexificationTopology X]

end

end Topology

end TauCeti

/-! ### Continuous scalar extension of `ℝ`-linear maps and equivalences -/

section BaseChangeComplex

open TauCeti

variable {W W' W'' : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [TopologicalSpace (ℂ ⊗[ℝ] W)] [IsComplexificationTopology W] [AddCommGroup W'] [Module ℝ W']
  [TopologicalSpace W'] [TopologicalSpace (ℂ ⊗[ℝ] W')] [IsComplexificationTopology W']
  [AddCommGroup W''] [Module ℝ W''] [TopologicalSpace W''] [TopologicalSpace (ℂ ⊗[ℝ] W'')]
  [IsComplexificationTopology W'']

namespace ContinuousLinearMap

end ContinuousLinearMap

namespace ContinuousLinearEquiv

end ContinuousLinearEquiv

end BaseChangeComplex

end

section LiftBaseChangeComplex

open scoped TensorProduct
open TauCeti

namespace ContinuousLinearMap

variable {W V : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [TopologicalSpace (ℂ ⊗[ℝ] W)] [IsComplexificationTopology W]
  [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul ℂ V]

end ContinuousLinearMap

end LiftBaseChangeComplex

namespace TauCeti

/-! ### Compact-convergence duals of complexifications -/

open scoped TensorProduct CompactConvergenceCLM

noncomputable section CompactDualComplexification

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [TopologicalSpace (ℂ ⊗[ℝ] E)] [IsComplexificationTopology E]

variable [TopologicalSpace (ℂ ⊗[ℝ] (E →L_c[ℝ] ℝ))]
  [IsComplexificationTopology (E →L_c[ℝ] ℝ)]

end CompactDualComplexification

noncomputable section CompactDualConjugation

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousNeg E]
  [TopologicalSpace (ℂ ⊗[ℝ] E)] [IsComplexificationTopology E]

variable [TopologicalSpace (ℂ ⊗[ℝ] (E →L_c[ℝ] ℝ))]
  [IsComplexificationTopology (E →L_c[ℝ] ℝ)]

section Naturality
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [ContinuousNeg F]
  [TopologicalSpace (ℂ ⊗[ℝ] F)] [IsComplexificationTopology F]
  [TopologicalSpace (ℂ ⊗[ℝ] (F →L_c[ℝ] ℝ))]
  [IsComplexificationTopology (F →L_c[ℝ] ℝ)]

end Naturality

end CompactDualConjugation

end TauCeti

section MaximalTotallyReal

open scoped TensorProduct
open TauCeti

namespace ContinuousLinearMap

variable {W V : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [TopologicalSpace (ℂ ⊗[ℝ] W)] [IsComplexificationTopology W]
  [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V]
  [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [FiniteDimensional ℝ W]
  [ContinuousSMul ℝ V] [T2Space V]

end ContinuousLinearMap

end MaximalTotallyReal

namespace TauCeti

section HomComplexification

noncomputable section

open scoped TensorProduct
variable {W D : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [AddCommGroup D] [Module ℝ D] [TopologicalSpace D]
  [IsTopologicalAddGroup D] [ContinuousSMul ℝ D]
  [TopologicalSpace (ℂ ⊗[ℝ] W)] [IsComplexificationTopology W]
  [TopologicalSpace (ℂ ⊗[ℝ] D)] [IsComplexificationTopology D]

open scoped TauCeti.Complexification

end
end HomComplexification
end TauCeti
