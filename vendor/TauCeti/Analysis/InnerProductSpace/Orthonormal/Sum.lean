/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/InnerProductSpace/Orthonormal/Sum.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Expansions and contractions against orthonormal families and bases

Finite sums over orthonormal families and bases recover linear maps from their matrix coefficients
and contract tensors in orthonormal frames, for instance when tracing the Ricci tensor to scalar
curvature:

* `Orthonormal.sum_sum_inner_smul`: contracting a double sum over an orthonormal family against
  `⟪v j, v i⟫` leaves its diagonal, `∑ i ∈ s, ∑ j ∈ s, ⟪v j, v i⟫ • X i j = ∑ i ∈ s, X i i`.
* `OrthonormalBasis.sum_apply_mul_inner`: a linear functional `ℓ` satisfies
  `∑ i, ℓ (b i) * ⟪b i, a⟫ = ℓ a`, the expansion of `a` in `b` pushed through `ℓ`.
* `OrthonormalBasis.sum_apply_mul_inner_starProjection`: replacing `⟪b i, a⟫` by
  `⟪P (b i), a⟫` in this expansion, for the orthogonal projection `P` onto a subspace `K`, while
  keeping the coefficients `ℓ (b i)`, gives `ℓ (P a)`.
* `OrthonormalBasis.sum_apply_mul_inner_sub_sum_apply_mul_inner_starProjection`: for the projection
  `P` onto `(𝕜 ∙ ν)ᗮ`, the resulting sum is tangential, and subtracting it from the original sum
  gives `ℓ (ν / ‖ν‖²) * ⟪ν, a⟫`, the part of `ℓ a` along `ν`.
* `OrthonormalBasis.inner_eq_sum_repr`: the inner product in coordinates,
  `⟪x, y⟫ = ∑ i, conj (b.repr x i) * b.repr y i`.
* `OrthonormalBasis.norm_le_sum_norm_inner`: the norm of a vector is at most the sum of the norms
  of its coordinates, `‖x‖ ≤ ∑ i, ‖⟪b i, x⟫‖`.
* `OrthonormalBasis.inner_sum_inner_smul`: expanding two vectors in `b` and reassembling along an
  orthonormal family `e` preserves their inner product,
  `⟪∑ i, ⟪b i, x⟫ • e i, ∑ i, ⟪b i, y⟫ • e i⟫ = ⟪x, y⟫`.
* `OrthonormalBasis.real_sum_inner_mul_inner`: Parseval's identity over `ℝ` with both inner
  products taken against the basis vector on the right, `∑ i, ⟪x, b i⟫ ⟪y, b i⟫ = ⟪x, y⟫`.
* `OrthonormalBasis.real_inner_fin_two`: in a real plane with orthonormal basis `b`,
  `⟪x, y⟫ = ⟪x, b₀⟫ ⟪y, b₀⟫ + ⟪x, b₁⟫ ⟪y, b₁⟫`.
* `OrthonormalBasis.sum_erase_norm_repr_sq_eq`: Parseval with one coordinate removed,
  `∑ j ≠ i₀, ‖b.repr x j‖ ^ 2 = ‖x‖ ^ 2 - ‖b.repr x i₀‖ ^ 2`.
* `OrthonormalBasis.sum_apply_mul_inner_mul_inner`: a scalar-valued bilinear map `B` satisfies
  `∑ i, ∑ j, B (u i) (v j) * ⟪u i, x⟫ * ⟪v j, y⟫ = B x y` in a pair of orthonormal bases.
* `OrthonormalBasis.bilin_eq_inner_mul_sum_add_sum_sum_inner_starProjection`: the same expansion
  of `B g w`, with `g` split along `ν` and the projections onto `(𝕜 ∙ ν)ᗮ` of the vectors of the
  first basis.
* `OrthonormalBasis.sum_inner_smul_rankOne`: an operator is the sum of its matrix coefficients
  times the corresponding rank-one operators.
* `OrthonormalBasis.sum_sum_inner_mul_inner_mul_inner`: the two-basis expansion
  `⟪x, T y⟫ = ∑ᵢ ∑ⱼ ⟪x, uᵢ⟫ ⟪uᵢ, T vⱼ⟫ ⟪vⱼ, y⟫`.
-/

public section

open InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

namespace Orthonormal

end Orthonormal

namespace OrthonormalBasis

section SingleBasis

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι]

/-- The inner product in the coordinates of an orthonormal basis:
`⟪x, y⟫ = ∑ i, conj (b.repr x i) * b.repr y i`. -/
theorem inner_eq_sum_repr (b : OrthonormalBasis ι 𝕜 E) (x y : E) :
    ⟪x, y⟫_𝕜 = ∑ i, conj (b.repr x i) * b.repr y i := by
  simp [← b.sum_inner_mul_inner x y, b.repr_apply_apply]

end SingleBasis

section Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

end Real

section TwoBases

variable {𝕜 E F ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [Fintype ι] [Fintype κ]

end TwoBases

end OrthonormalBasis
