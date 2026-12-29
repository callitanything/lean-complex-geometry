/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/ExteriorPower/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Algebra.Lie.ExteriorPower
public import TauCeti.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.Square
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.LinearAlgebra.ExteriorPower.BilinForm
public import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Norms and linear isometries of exterior powers

The exterior powers `⋀[ℝ]^n E` of a finite-dimensional real inner product space carry Mathlib's
induced inner product, with `⟪v₁ ∧ ⋯ ∧ vₙ, w₁ ∧ ⋯ ∧ wₙ⟫ = det ⟪vⱼ, wᵢ⟫`. This file identifies that
inner product with `(innerₗ E).sesqExteriorPower n` and proves that the
map `⋀ⁿ f` induced by a linear isometry `f` preserves it, so that rotations of an oriented space
act isometrically on its forms, and that infinitesimal rotations, the skew-adjoint endomorphisms,
act skew-adjointly on forms of every degree. It also records that the norm of a wedge
`v₁ ∧ ⋯ ∧ vₙ` is the volume of the parallelepiped spanned by the `vᵢ`, bounded by Hadamard's
inequality. For a real-linear `P : E → ℂ`, it names the two-vector `p₁ ∧ p₂` of the gradients of
`Re P` and `Im P`, which represents the two-form `Im (conj (P u) P w)`. Finally, it packages the
skew endomorphism `u ↦ u ⌟ F` of a two-vector `F`, the operator that represents the two-form
`ω(u, w) = ⟪F, u ∧ w⟫` through the inner product.

## Main definitions

* `ContinuousLinearMap.gradientWedge P`: the wedge `p₁ ∧ p₂` of the vectors representing the
  real and imaginary parts of a complex-valued covector `P`.
* `TauCeti.twoVectorContraction F`: the skew endomorphism `u ↦ u ⌟ F` of a two-vector, with
  `⟪u ⌟ F, w⟫ = ⟪F, u ∧ w⟫`.
* `TauCeti.twoVectorAlternatingSum θ a b c`: the alternating sum
  `θ(a)(b, c) - θ(b)(a, c) + θ(c)(a, b)` of a map with values in two-vectors, which is
  `dω(a, b, c)` for `θ v = ∇_v ω` and a torsion-free connection. It is linear in `θ` and
  alternating in `a`, `b`, `c` (`TauCeti.twoVectorAlternatingSum_swap₁₂`,
  `TauCeti.twoVectorAlternatingSum_swap₂₃`).

## Main results

* `exteriorPower.sesqExteriorPower_innerₗ`: `(innerₗ E).sesqExteriorPower n = innerₗ (⋀[ℝ]^n E)`.
* `exteriorPower.inner_map_map`: `⟪⋀ⁿ f x, ⋀ⁿ f y⟫ = ⟪x, y⟫` for a linear isometry `f`.
* `exteriorPower.norm_map`, `exteriorPower.norm_map_linearIsometryEquiv`: `‖⋀ⁿ f x‖ = ‖x‖` for a
  linear isometry `f`.
* `LinearMap.norm_exteriorPower_map_comp_le`: submultiplicativity of the operator norms of exterior
  powers, `‖⋀ⁿ(A B)‖ ≤ ‖⋀ⁿA‖ ‖⋀ⁿB‖`.
* `exteriorPower.inner_ιMulti_two`: `⟪a ∧ b, u ∧ w⟫ = ⟪a, u⟫ ⟪b, w⟫ - ⟪a, w⟫ ⟪b, u⟫`, and
  `exteriorPower.orthonormal_ιMulti_two_of_orthonormal`: for an orthonormal triple `e, x, y`, the
  wedges `e ∧ x` and `e ∧ y` are orthonormal.
* `Orthonormal.orthonormal_ιMulti_two_add_one_add_two`: for an orthonormal triple `v`, the wedges
  `v 1 ∧ v 2`, `v 2 ∧ v 0`, `v 0 ∧ v 1` are orthonormal.
* `exteriorPower.ext_inner_ιMulti`: elements of `⋀ⁿ E` with the same inner products against all
  wedges of vectors are equal, and `exteriorPower.linearMap_ext_inner_ιMulti` is the
  corresponding extensionality principle for linear maps between exterior powers;
  `exteriorPower.ext_inner_ιMulti_two` and `exteriorPower.linearMap_ext_inner_ιMulti_two` test
  only against wedges `u ∧ w` of two vectors.
* `exteriorPower.inner_lieMap_left`: the derivation action `D_A` of a skew-adjoint `A` on
  `⋀ⁿ E` is skew-adjoint, `⟪D_A x, y⟫ = -⟪x, D_A y⟫`.
* `OrthonormalBasis.sum_norm_sq_ιMulti_two`: contraction of squared wedge norms in a basis.
* `OrthonormalBasis.inner_toBasis_exteriorPower`: the induced basis of `⋀ⁿ E` is orthonormal.
* `OrthonormalBasis.ιMulti_two_eq_sum`, `OrthonormalBasis.inner_ιMulti_two_eq_sum`,
  `OrthonormalBasis.eq_sum_inner_smul_ιMulti_two`,
  `OrthonormalBasis.norm_sq_eq_sum_sq_inner_ιMulti_two`: the coordinates of two-vectors in the
  basis `bᵢ ∧ bⱼ` induced by an orthonormal basis `b` of a four-dimensional space.
* `OrthonormalBasis.wedgeTwoBasis`: the orthonormal basis `bᵢ ∧ bⱼ`, `i < j`, of `⋀² E` indexed
  by `Fin 6`.
* `exteriorPower.norm_ιMulti_sq`: `‖v₁ ∧ ⋯ ∧ vₙ‖ ^ 2` is the Gram determinant of `v`.
* `exteriorPower.norm_ιMulti_le_prod_norm`: Hadamard's inequality `‖v₁ ∧ ⋯ ∧ vₙ‖ ≤ ∏ ‖vᵢ‖`, and
  `exteriorPower.norm_ιMulti_two_le`: its case `‖u ∧ w‖ ≤ ‖u‖ ‖w‖` of two vectors.
* `exteriorPower.norm_ιMulti_comp_linearIsometry`, `exteriorPower.norm_ιMulti_comp_perm`,
  `exteriorPower.norm_ιMulti_update_smul`: the volume of a frame is invariant under linear
  isometries and reorderings, and scales by `|c|` when one vector is multiplied by `c`.
* `Orthonormal.norm_ιMulti`: orthonormal frames, the empty frame among them, have volume one.
* `Orthonormal.ιMulti_eq_ιMulti_iff`: two orthonormal frames have the same wedge exactly when they
  differ by a special orthogonal change of frame.
* `exteriorPower.ιMulti_eq_norm_smul_gramSchmidtNormed`: for every `n`-frame `v` with normalized
  Gram-Schmidt frame `u`, `v₁ ∧ ⋯ ∧ vₙ = ‖v₁ ∧ ⋯ ∧ vₙ‖ • (u₁ ∧ ⋯ ∧ uₙ)`. Its corollary
  `exteriorPower.exists_orthonormal_span_eq_and_ιMulti_eq_norm_smul`: every linearly independent
  `n`-frame admits an orthonormal `n`-frame with the same span and this wedge identity.
* `ContinuousLinearMap.inner_gradientWedge_ιMulti`: for a real-linear `P : E → ℂ`, the two-form
  `Im (conj (P u) P w)` is represented by `p₁ ∧ p₂`, `⟪p₁ ∧ p₂, u ∧ w⟫ = Im (conj (P u) P w)`,
  and `ContinuousLinearMap.norm_gradientWedge_le`: `‖p₁ ∧ p₂‖ ≤ ‖P‖ ^ 2`.
* `TauCeti.inner_twoVectorContraction_apply`: the contraction `u ⌟ F` of a two-vector
  `F ∈ ⋀² V` by `⟪u, ·⟫` (`TauCeti.twoVectorContraction`) represents the two-form of `F`,
  `⟪u ⌟ F, w⟫ = ⟪F, u ∧ w⟫`: on two-forms, wedging with `u` is adjoint to contracting with
  `⟪u, ·⟫`. So `u ↦ u ⌟ F` is skew-adjoint (`TauCeti.inner_twoVectorContraction_apply_left`).
* `TauCeti.twoVectorContraction_eq_neg_exteriorSquareEquivSkewAdjoint`: in finite dimension, up to
  sign `F ↦ (u ↦ u ⌟ F)` is the identification
  `LinearMap.BilinForm.exteriorSquareEquivSkewAdjoint` of `⋀² V` with the skew-adjoint
  endomorphisms for the inner product; on any real inner product space (finite-dimensional or not),
  `F ↦ (u ↦ u ⌟ F)` is injective (`TauCeti.twoVectorContraction_injective`).
-/

public section

namespace exteriorPower

open scoped RealInnerProductSpace

/-! ### Inner products, isometries, and skew-adjoint derivations -/

section InnerProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}

/-- The map of exterior powers induced by a linear isometry preserves the inner product. -/
theorem inner_map_map (f : E →ₗᵢ[ℝ] F) (x y : ⋀[ℝ]^n E) :
    ⟪map n f.toLinearMap x, map n f.toLinearMap y⟫ = ⟪x, y⟫ := by
  -- On wedge products both sides are the Gram determinants of the same inner products.
  have hbil : (innerₗ (⋀[ℝ]^n F)).compl₁₂ (map n f.toLinearMap) (map n f.toLinearMap) =
      innerₗ (⋀[ℝ]^n E) :=
    linearMap_ext (AlternatingMap.ext fun u ↦ linearMap_ext (AlternatingMap.ext fun v ↦ by
      simp [map_apply_ιMulti, inner_ιMulti_ιMulti, Function.comp_def]))
  simpa using LinearMap.congr_fun₂ hbil x y

/-- The inner product of two wedges of two vectors is their `2 × 2` Gram determinant. -/
theorem inner_ιMulti_two (a b u w : E) :
    ⟪ιMulti ℝ 2 ![a, b], ιMulti ℝ 2 ![u, w]⟫ = ⟪a, u⟫ * ⟪b, w⟫ - ⟪a, w⟫ * ⟪b, u⟫ := by
  simp [inner_ιMulti_ιMulti, Matrix.det_fin_two]
  ring

/-- Elements of `⋀ⁿ E` are determined by their inner products with wedges of vectors, since these
wedges span `⋀ⁿ E`. -/
theorem ext_inner_ιMulti {x y : ⋀[ℝ]^n E} (h : ∀ v, ⟪x, ιMulti ℝ n v⟫ = ⟪y, ιMulti ℝ n v⟫) :
    x = y := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  have : innerₗ (⋀[ℝ]^n E) (x - y) = 0 := by
    refine LinearMap.ext_on (ιMulti_span ℝ n E) ?_
    rintro _ ⟨v, rfl⟩
    simp [h]
  simpa only [innerₗ_apply_apply, LinearMap.zero_apply] using LinearMap.congr_fun this (x - y)

/-- Two-vectors are determined by their inner products with the wedges `u ∧ w` of two vectors:
the form of `ext_inner_ιMulti` whose hypothesis matches the lemmas stated for `ιMulti ℝ 2 ![u, w]`,
such as `inner_ιMulti_two`. -/
theorem ext_inner_ιMulti_two {x y : ⋀[ℝ]^2 E}
    (h : ∀ u w, ⟪x, ιMulti ℝ 2 ![u, w]⟫ = ⟪y, ιMulti ℝ 2 ![u, w]⟫) : x = y :=
  ext_inner_ιMulti fun v ↦ by
    rw [← FinVec.etaExpand_eq v]
    exact h (v 0) (v 1)

/-- **Skew-adjoint endomorphisms act skew-adjointly on exterior powers**: if
`⟪A u, w⟫ = -⟪u, A w⟫` for all `u, w`, then the derivation action `D_A` on `⋀ⁿ E`, which applies
`A` to one factor of a wedge at a time, satisfies `⟪D_A x, y⟫ = -⟪x, D_A y⟫`. -/
theorem inner_lieMap_left {A : E →ₗ[ℝ] E}
    (hA : ∀ u w, ⟪A u, w⟫ = -⟪u, A w⟫) (x y : ⋀[ℝ]^n E) :
    ⟪lieMap n A x, y⟫ = -⟪x, lieMap n A y⟫ := by
  -- On wedges, the two sides are sums of Gram determinants with one column, respectively one
  -- row, replaced; by Jacobi's formula both sums are traces against the adjugate.
  have key (v w : Fin n → E) :
      ⟪lieMap n A (ιMulti ℝ n v), ιMulti ℝ n w⟫ =
        -⟪ιMulti ℝ n v, lieMap n A (ιMulti ℝ n w)⟫ := by
    let G : Matrix (Fin n) (Fin n) ℝ := .of fun i j ↦ ⟪v j, w i⟫
    let B : Matrix (Fin n) (Fin n) ℝ := .of fun i j ↦ ⟪v j, A (w i)⟫
    have hcol (j : Fin n) : (Matrix.of fun i c ↦ ⟪Function.update v j (A (v j)) c, w i⟫) =
        G.updateCol j fun i ↦ (-B) i j := by
      ext i c
      rcases eq_or_ne c j with rfl | h
      · simp [G, B, hA]
      · simp [G, B, h]
    have hrow (i : Fin n) : (Matrix.of fun r c ↦ ⟪v c, Function.update w i (A (w i)) r⟫) =
        G.updateRow i (B i) := by
      ext r c
      rcases eq_or_ne r i with rfl | h
      · simp [G, B]
      · simp [G, B, h]
    simp only [lieMap_apply_ιMulti, sum_inner, inner_sum, inner_ιMulti_ιMulti, hcol, hrow,
      Matrix.sum_det_updateCol_eq_trace_adjugate_mul,
      Matrix.sum_det_updateRow_eq_trace_adjugate_mul, Matrix.mul_neg, Matrix.trace_neg]
  have hbil : (innerₗ (⋀[ℝ]^n E)).compl₁₂ (lieMap n A) LinearMap.id =
      -(innerₗ (⋀[ℝ]^n E)).compl₂ (lieMap n A) :=
    linearMap_ext (AlternatingMap.ext fun v ↦ linearMap_ext (AlternatingMap.ext fun w ↦ by
      simpa only [LinearMap.compAlternatingMap_apply, LinearMap.compl₁₂_apply,
        LinearMap.compl₂_apply, LinearMap.neg_apply, LinearMap.id_apply, innerₗ_apply_apply]
        using key v w))
  simpa using LinearMap.congr_fun₂ hbil x y

/-! ### Norms and volumes of frames -/

end InnerProduct

/-! ### Extensionality of linear maps into an exterior power -/

section LinearMapExt

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}

/-- Linear maps `⋀² E → ⋀² F` agree when their values on wedges `a ∧ b` have the same inner
products with all wedges `u ∧ w`: the two-vector form of `linearMap_ext_inner_ιMulti`. -/
theorem linearMap_ext_inner_ιMulti_two {f g : ⋀[ℝ]^2 E →ₗ[ℝ] ⋀[ℝ]^2 F}
    (h : ∀ a b u w, ⟪f (ιMulti ℝ 2 ![a, b]), ιMulti ℝ 2 ![u, w]⟫ =
      ⟪g (ιMulti ℝ 2 ![a, b]), ιMulti ℝ 2 ![u, w]⟫) :
    f = g :=
  linearMap_ext (AlternatingMap.ext fun v ↦ ext_inner_ιMulti_two fun u w ↦ by
    rw [← FinVec.etaExpand_eq v]
    exact h (v 0) (v 1) u w)

end LinearMapExt

end exteriorPower

namespace Orthonormal

open exteriorPower
open scoped RealInnerProductSpace

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

end FiniteDimensional

end Orthonormal

namespace ContinuousLinearMap

open exteriorPower
open scoped RealInnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section FiniteDimensional

variable [FiniteDimensional ℝ E]

end FiniteDimensional

end ContinuousLinearMap

namespace LinearMap

open exteriorPower

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

end LinearMap

namespace OrthonormalBasis

open scoped RealInnerProductSpace

section General

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

/-- The basis of `⋀ⁿ E` induced by an orthonormal basis `b` of `E` is orthonormal. -/
theorem inner_toBasis_exteriorPower [LinearOrder ι] (b : OrthonormalBasis ι ℝ E) (n : ℕ)
    (u v : Set.powersetCard ι n) :
    ⟪b.toBasis.exteriorPower n u, b.toBasis.exteriorPower n v⟫ = if u = v then 1 else 0 := by
  rw [← OrthonormalBasis.toBasis_exteriorPower, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.inner_eq_ite]

end General

/-! ### Two-vectors in an orthonormal frame of a four-dimensional space -/

section FinFour

open exteriorPower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section FiniteDimensional

variable [FiniteDimensional ℝ E]

end FiniteDimensional

end FinFour

end OrthonormalBasis

namespace TauCeti

open _root_.exteriorPower
open scoped RealInnerProductSpace

/-! ### Contraction of a two-vector into a skew-adjoint endomorphism -/

section TwoVectorContraction

open CliffordAlgebra

section Seminormed

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

end Seminormed

section Normed

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section FiniteDimensional

variable [FiniteDimensional ℝ V]

end FiniteDimensional

end Normed

end TwoVectorContraction

/-! ### Alternating sum of a two-vector-valued map -/

section TwoVectorAlternatingSum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

end TwoVectorAlternatingSum

end TauCeti
