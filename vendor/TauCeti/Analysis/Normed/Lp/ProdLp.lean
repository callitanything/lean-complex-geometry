/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Lp/ProdLp.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.RingTheory.Idempotents.SquareRootOne
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Normed.Operator.Compact.Pi
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The `ℓ^p` product: coordinate bounds, components of indicators, and block sums

Mathlib bounds each factor of `WithLp p (α × β)` by the whole (`WithLp.norm_fst_le` and
`WithLp.norm_snd_le`) and computes the norm exactly for `p = 1` and `p = 2`.  This file records
the opposite bound, valid for every exponent `1 ≤ p ≤ ∞`: the `ℓ^p` norm of a pair is at most the
sum of the norms of its two components.  For `p = 1` the bound is an identity for every pair.
It also records that the `ℓ^p` norm is monotone and positively homogeneous in the component norms.
An open set containing `K × {0}`, for a compact set `K`, contains a whole tube
`{(x', y) | dist x' x < δ, ‖y‖ < δ}` around it, and a neighbourhood of a point `(a, b)` contains a
box `{(x, y) | dist x a < ε, dist y b < ε}`.

It also records that taking a component of `WithLp p (α × β)` commutes with `Set.indicator`, as
Mathlib's `norm_indicator_eq_indicator_norm` does for the norm, that an indexed family of pairs in
`WithLp p (α × β)` has bounded range if and only if each coordinate family does, and that a graph
map `x ↦ (f x, u x)` into `WithLp p (E × V)` is the sum of `f` and `u` followed by the inclusions
of the two factors. The dimension of `WithLp p (M × M')` is the sum of the dimensions of the
factors.

Finally, it bundles the componentwise action of two continuous linear maps `f` and `g` on
`WithLp p (α × β)` as a continuous linear map `f.withLpProdMap p g`, the continuous counterpart of
Mathlib's `LinearIsometry.withLpProdMap`. For `p = 2` and inner product spaces this is the
orthogonal block sum `f ⊕ g`. It is compatible with the algebraic operations on the pair
`(f, g)` and continuous in it, its rank is the sum of the ranks of `f` and `g`, it is invertible
exactly when `f` and `g` are, with the block sum of the inverses as its inverse, so the spectrum
of a block sum of endomorphisms is the union of their spectra, it is compact when `f` and `g`
are, and its operator norm is the larger of the two operator norms. The
projections onto the factors and the inclusions of the factors are contractions, and fixing one
coordinate embeds the other factor isometrically into `WithLp p (α × β)`, and as a closed subset
when the fixed coordinate's factor is `T1`. The diagonal `{(x, x)}` of
`WithLp p (M × M)` is a submodule, isomorphic to `M` through `x ↦ (x, x)`. A kernel on
`WithLp p (X × Y)` consisting of the pairs whose components lie in the ranges of two injective
linear maps is identified with the product of their sources.

## Main statements

* `WithLp.prod_norm_le_norm_fst_add_norm_snd` — the bound `‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖`.
* `WithLp.prod_norm_eq_norm_fst_of_snd_eq_zero`, `WithLp.prod_norm_eq_norm_snd_of_fst_eq_zero` —
  a pair with one vanishing component has the norm of the other.
* `IsCompact.exists_pos_forall_toLp_mem` — an open set containing `K × {0}`, for a compact set
  `K`, contains a tube `{(x', y) | dist x' x < δ, ‖y‖ < δ}` around it.
* `WithLp.exists_pos_forall_toLp_mem_of_mem_nhds` — a neighbourhood of `(a, b)` contains a box
  `{(x, y) | dist x a < ε, dist y b < ε}`.
* `WithLp.prod_norm_nonneg` — the norm of a pair is nonnegative, in possibly noncommutative
  seminormed groups.
* `WithLp.prod_mul_norm_le_mul_norm` — componentwise bounds `c * ‖x.i‖ ≤ d * ‖y.i‖` give
  `c * ‖x‖ ≤ d * ‖y‖`.
* `TauCeti.snd_lt_one` — a unit vector in `E × ℝ` other than `(0, 1)` has last coordinate
  strictly less than `1`.
* `WithLp.fst_indicator`, `WithLp.snd_indicator` — a component of an indicator is the indicator
  of the component.
* `TauCeti.isBounded_range_toLp` — `Set.range (fun i ↦ WithLp.toLp p (f i, g i))` is bounded if
  and only if `Set.range f` and `Set.range g` are bounded.
* `TauCeti.toLp_prodMk_eq_add` — `x ↦ (f x, u x)` is `x ↦ ι₁ (f x) + ι₂ (u x)`.
* `ContinuousLinearMap.withLpProdMap` — the block sum `f ⊕ g` on `WithLp p (α × β)`.
* `LinearMap.rank_withLpMap` — lifting a linear map to `WithLp` preserves its rank.
* `WithLp.finrank_prod` — `WithLp p (M × M')` has dimension `finrank M + finrank M'`.
* `ContinuousLinearMap.rank_withLpProdMap` — `rank (f ⊕ g) = rank f + rank g`.
* `ContinuousLinearMap.halfOneAdd_withLpProdMap` — `(1 + f ⊕ g) / 2` is the block sum of the
  `(1 + f) / 2` and `(1 + g) / 2`.
* `ContinuousLinearMap.finrank_range_withLpProdMap`,
  `ContinuousLinearMap.finiteDimensional_range_withLpProdMap_iff` — the same for finite ranks.
* `ContinuousLinearMap.isInvertible_withLpProdMap_iff` — `f ⊕ g` is invertible exactly when `f`
  and `g` are.
* `ContinuousLinearMap.inverse_withLpProdMap` — `(f ⊕ g)⁻¹ = f⁻¹ ⊕ g⁻¹` for invertible `f`, `g`.
* `IsCompactOperator.withLpProdMap` — a block sum of compact operators is compact.
* `ContinuousLinearMap.spectrum_withLpProdMap` — the spectrum of `f ⊕ g` is the union of the
  spectra of `f` and `g`.
* `ContinuousLinearMap.norm_withLpProdMap` — `‖f ⊕ g‖ = max ‖f‖ ‖g‖`.
* `ContinuousLinearMap.kerEquivProdOfInjective` — a kernel on `WithLp p (X × Y)` that is the
  product of the ranges of two injective linear maps is equivalent to the product of their
  sources.
* `WithLp.norm_fstL_le_one`, `WithLp.norm_sndL_le_one`,
  `WithLp.norm_prodContinuousLinearEquiv_symm_comp_inl_le_one`,
  `WithLp.norm_prodContinuousLinearEquiv_symm_comp_inr_le_one` — the projections onto and the
  inclusions of the factors are contractions.
* `WithLp.inlL2`, `WithLp.inrL2` — the embeddings `x ↦ (x, 0)` and `y ↦ (0, y)` of the factors
  into `WithLp 2 (E × F)`, right inverses of the projections `WithLp.fstL` and `WithLp.sndL`, which
  are therefore surjective (`WithLp.fstL_surjective`, `WithLp.sndL_surjective`); continuous linear
  maps on `WithLp 2 (E × F)` agreeing along both embeddings are equal
  (`ContinuousLinearMap.ext_inlL2_inrL2`).
* `WithLp.isometry_toLp_prodMk_left`, `WithLp.isometry_toLp_prodMk_right` — fixing one coordinate
  embeds the other factor isometrically into `WithLp p (α × β)`.
* `WithLp.isClosedEmbedding_toLp_prodMk_left`, `WithLp.isClosedEmbedding_toLp_prodMk_right` — the
  slice inclusions `y ↦ (a, y)` and `t ↦ (t, y)` into `WithLp p (X × Y)` are closed embeddings.
* `WithLp.diagonal`, `WithLp.diagonalEquiv` — the diagonal of `WithLp p (M × M)` and its
  isomorphism `x ↦ (x, x)` with `M`.
* `LinearIsometryEquiv.toLinearEquiv_withLpProdAssoc` — the underlying linear equivalence of
  `LinearIsometryEquiv.withLpProdAssoc` is `LinearEquiv.withLpProdAssoc`.
-/

public section

open scoped ENNReal NNReal

universe u v

namespace TauCeti

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β : Type*}

/-- The `ℓ^p` norm of a pair is at most the sum of the norms of its two components. -/
theorem _root_.WithLp.prod_norm_le_norm_fst_add_norm_snd [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] (x : WithLp p (α × β)) :
    ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ :=
  calc ‖x‖ = ‖WithLp.idemFst x + WithLp.idemSnd x‖ :=
        congrArg norm ((DFunLike.congr_fun WithLp.idemFst_add_idemSnd x).trans
          (AddMonoid.End.one_apply x)).symm
    _ ≤ ‖WithLp.idemFst x‖ + ‖WithLp.idemSnd x‖ := norm_add_le _ _
    _ = ‖x.fst‖ + ‖x.snd‖ := by
        rw [WithLp.idemFst_apply, WithLp.idemSnd_apply, WithLp.norm_toLp_fst,
          WithLp.norm_toLp_snd]

section Real

variable {E : Type*} [NormedAddCommGroup E]

end Real

section Indicator

variable {p : ℝ≥0∞} {ι α β : Type*} [AddCommGroup α] [AddCommGroup β] {s : Set ι}

end Indicator

section Bornology

variable {p : ℝ≥0∞} {ι : Sort*} {α β : Type*} [Bornology α] [Bornology β]

end Bornology

section Nhds

variable {p : ℝ≥0∞} {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

end Nhds

section Graph

variable {p : ℝ≥0∞} {𝕜 : Type*} [NormedField 𝕜]

end Graph

end TauCeti

namespace LinearMap

end LinearMap

namespace ContinuousLinearMap

section Topological

variable (p : ℝ≥0∞) {𝕜 α β α' β' : Type*} [Semiring 𝕜]
  [TopologicalSpace α] [AddCommGroup α] [Module 𝕜 α]
  [TopologicalSpace β] [AddCommGroup β] [Module 𝕜 β]
  [TopologicalSpace α'] [AddCommGroup α'] [Module 𝕜 α']
  [TopologicalSpace β'] [AddCommGroup β'] [Module 𝕜 β']

variable {p}

end Topological

section Seminormed

-- `Fact (1 ≤ p)` and the seminorms on `α'` and `β'` provide the topological additive group
-- structure on `WithLp p (α' × β')`, which the operations on continuous linear maps into it need.
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {𝕜 α β α' β' : Type*} [Semiring 𝕜]
  [TopologicalSpace α] [AddCommGroup α] [Module 𝕜 α]
  [TopologicalSpace β] [AddCommGroup β] [Module 𝕜 β]
  [SeminormedAddCommGroup α'] [Module 𝕜 α'] [SeminormedAddCommGroup β'] [Module 𝕜 β']

end Seminormed

section SeminormedRing

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {𝕜 α β α' β' : Type*} [Ring 𝕜]
  [TopologicalSpace α] [AddCommGroup α] [Module 𝕜 α]
  [TopologicalSpace β] [AddCommGroup β] [Module 𝕜 β]
  [SeminormedAddCommGroup α'] [Module 𝕜 α'] [SeminormedAddCommGroup β'] [Module 𝕜 β']

end SeminormedRing

section DivisionRing

variable {p : ℝ≥0∞} {𝕜 α β α' β' : Type*} [DivisionRing 𝕜]
  [TopologicalSpace α] [AddCommGroup α] [Module 𝕜 α]
  [TopologicalSpace β] [AddCommGroup β] [Module 𝕜 β]
  [TopologicalSpace α'] [AddCommGroup α'] [Module 𝕜 α']
  [TopologicalSpace β'] [AddCommGroup β'] [Module 𝕜 β']

end DivisionRing

section Normed

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {𝕜 α β α' β' : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup α] [NormedSpace 𝕜 α] [SeminormedAddCommGroup β] [NormedSpace 𝕜 β]
  [SeminormedAddCommGroup α'] [NormedSpace 𝕜 α'] [SeminormedAddCommGroup β'] [NormedSpace 𝕜 β']

end Normed

section KerEquivProd

variable {p : ℝ≥0∞} {R X Y Z M₁ M₂ : Type*} [Semiring R] [AddCommGroup X] [Module R X]
  [TopologicalSpace X] [AddCommGroup Y] [Module R Y] [TopologicalSpace Y] [AddCommGroup Z]
  [Module R Z] [TopologicalSpace Z] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂]
  [Module R M₂] (T : WithLp p (X × Y) →L[R] Z) {ι₁ : M₁ →ₗ[R] X} {ι₂ : M₂ →ₗ[R] Y}
  (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂)
  (hT : ∀ w, T w = 0 ↔ w.fst ∈ LinearMap.range ι₁ ∧ w.snd ∈ LinearMap.range ι₂)

end KerEquivProd

end ContinuousLinearMap

namespace WithLp

section Contraction

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 α β : Type*) [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup α] [NormedSpace 𝕜 α] [SeminormedAddCommGroup β] [NormedSpace 𝕜 β]

end Contraction

section Inclusion

variable (𝕜 E F : Type*) [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

end Inclusion

section Embedding

open Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

end Embedding

/-! ### The diagonal -/

section Diagonal

variable (p : ℝ≥0∞) (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M]

variable [TopologicalSpace M]

variable {p R M}

end Diagonal

end WithLp

namespace LinearIsometryEquiv

end LinearIsometryEquiv
