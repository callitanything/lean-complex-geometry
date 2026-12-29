/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/ContinuousLinearMap/Index.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Algebra.Module.LinearMap.Index
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Index of continuous linear maps

The index of a continuous linear map is the integer `dim ker T − dim coker T`. Mathlib
already develops the purely algebraic `LinearMap.index`; this file transfers its elementary API to
continuous linear maps. The value is junk when the kernel or cokernel is infinite-dimensional,
following Mathlib's convention for `LinearMap.index`. The definition and its elementary formulas
need only algebraic module structures and topologies; continuity hypotheses are confined to the
operations that need them.

## Main declarations

* `ContinuousLinearMap.index`: the index of a continuous linear map.
* `ContinuousLinearMap.index_eq_finrank_sub`: the defining dimension formula.
* `ContinuousLinearMap.index_eq_of_finiteDimensional`: between finite-dimensional spaces,
  the index is the dimension of the domain minus the dimension of the codomain.
* `ContinuousLinearMap.index_zero`: the index of the zero map is the difference of the dimensions.
* `ContinuousLinearMap.index_id`, `ContinuousLinearEquiv.index_eq_zero`, and
  `index_eq_zero_of_bijective`: identities, continuous linear equivalences, and bijective maps have
  index zero.
* `ContinuousLinearMap.index_smul` and `index_neg`: nonzero rescaling and negation preserve
  the index.
* `ContinuousLinearMap.index_equiv_comp` and `index_comp_equiv`: composition with a
  continuous linear equivalence preserves the index.
* `ContinuousLinearMap.index_prodMap` and `index_piMap`: the index is additive under binary and
  finite products with finite free kernels and cokernels.
* `ContinuousLinearMap.finiteDimensional_ker_prodMap`: a product of operators with
  finite-dimensional kernels has finite-dimensional kernel.
* `ContinuousLinearMap.index_of_surjective` and `index_of_injective`: the index in the one-sided
  cases.
* `ContinuousLinearMap.index_restrictScalars`: restricting scalars along a tower of division rings
  `K → L` multiplies the index by `finrank K L`; `index_restrictScalars_real` specializes this
  to the realification of a complex-linear map, whose index is twice the complex index.
* `ContinuousLinearMap.finrank_ker_eq_iff_index_eq` and
  `bijective_of_surjective_of_index_eq_zero`: index zero detects bijectivity for a surjective map
  with finite-dimensional kernel; `bijective_of_injective_of_index_eq_zero` does the same for an
  injective map with finite-dimensional cokernel.
* `ContinuousLinearMap.surjective_of_index_eq_finrank_ker`: a map with finite-dimensional cokernel
  whose index is the dimension of its kernel is surjective.

The sign convention follows McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*,
Appendix A.1.
-/

public section

namespace ContinuousLinearMap

open Module

section Ring

variable {𝕜 : Type*} [Ring 𝕜]
variable {E F G : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
variable [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]

/-- The **index** of a continuous linear map, `dim ker T − dim coker T`, defined as the index of
the underlying linear map. -/
noncomputable def index (T : E →L[𝕜] F) : ℤ := (T : E →ₗ[𝕜] F).index

/-- The index as the algebraic index of the underlying linear map. -/
lemma index_def (T : E →L[𝕜] F) : index T =
    (T : E →ₗ[𝕜] F).index := (rfl)

/-- The index is `dim ker T − dim coker T`. -/
lemma index_eq_finrank_sub (T : E →L[𝕜] F) :
    index T = (finrank 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)) : ℤ) -
      finrank 𝕜 (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)) := by
  rw [index_def]
  exact LinearMap.index_eq_finrank_sub

/-- A surjective continuous linear map has index the dimension of its kernel. -/
lemma index_of_surjective [Nontrivial 𝕜] (T : E →L[𝕜] F) (hT : Function.Surjective T) :
    T.index = (finrank 𝕜 T.ker : ℤ) := by
  rw [index_eq_finrank_sub, LinearMap.range_eq_top.mpr hT]
  simp [Module.finrank_zero_of_subsingleton]

/-- For a surjective continuous linear map, having index `n` and having a kernel of dimension `n`
are the same statement. -/
lemma finrank_ker_eq_iff_index_eq [Nontrivial 𝕜] {n : ℕ} (T : E →L[𝕜] F)
    (hT : Function.Surjective T) :
    finrank 𝕜 T.ker = n ↔ T.index = n := by
  rw [T.index_of_surjective hT, Nat.cast_inj]

/-- Postcomposing with a continuous linear equivalence leaves the index unchanged. -/
@[simp] lemma index_equiv_comp (T : E →L[𝕜] F) (e : F ≃L[𝕜] G) :
    index ((e : F →L[𝕜] G).comp T) = index T := by
  rw [index_def, index_def,
    toLinearMap_comp,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
  rw [LinearMap.index_equiv_comp]

/-- Precomposing with a continuous linear equivalence leaves the index unchanged. -/
@[simp] lemma index_comp_equiv (T : E →L[𝕜] F) (e : G ≃L[𝕜] E) :
    index (T.comp (e : G →L[𝕜] E)) = index T := by
  rw [index_def, index_def,
    toLinearMap_comp,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
  rw [LinearMap.index_comp_equiv]

end Ring

section Prod

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [Ring 𝕜] [StrongRankCondition 𝕜]
variable [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
variable [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
variable [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
variable [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]

end Prod

section Pi

variable {𝕜 ι : Type*} [Ring 𝕜] [StrongRankCondition 𝕜] [Fintype ι] {E F : ι → Type*}
variable [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
variable [∀ i, AddCommGroup (F i)] [∀ i, Module 𝕜 (F i)] [∀ i, TopologicalSpace (F i)]

end Pi

section DivisionRing

variable {𝕜 : Type*} [DivisionRing 𝕜]
variable {E F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

end DivisionRing

section Field

variable {𝕜 : Type*} [Field 𝕜]
variable {E F : Type*}
variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousConstSMul 𝕜 F]

end Field

section RestrictScalars

variable (K : Type*) {L E F : Type*} [DivisionRing K] [DivisionRing L] [Module K L]
  [AddCommGroup E] [Module K E] [Module L E] [IsScalarTower K L E] [TopologicalSpace E]
  [AddCommGroup F] [Module K F] [Module L F] [IsScalarTower K L F] [TopologicalSpace F]

end RestrictScalars

section Complex

variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [Module ℂ F] [IsScalarTower ℝ ℂ F] [TopologicalSpace F]

end Complex

end ContinuousLinearMap
