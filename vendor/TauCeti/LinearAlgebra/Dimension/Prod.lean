/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/Dimension/Prod.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The dimension of a product of modules

Mathlib's `Module.finrank_prod` computes the dimension of `M × M'` for finite free modules. For
`M × M` no finiteness is needed: if `M` is not finite then neither is `M × M`, and both
dimensions are `0` by convention. So `finrank (M × M) = 2 * finrank M` for every free module `M`
over a semiring with the strong rank condition (`Module.finrank_prod_self`).

A free module of positive dimension is finite, so the dimensions of factors of dimensions
`m + 1` and `n + 1` add without a separate finiteness hypothesis
(`Module.finrank_prod_eq_succ`). The sum is written `d + 1` together with a proof of
`(m + 1) + (n + 1) = d + 1`, the form used for products of local orientations. Dimensions cancel:
a finite module `M` isomorphic to `M × M'` forces `finrank M' = 0`
(`LinearEquiv.finrank_eq_zero_of_self_prod`).

For a finite-dimensional vector space `V` over a field `K`, the space `V × V^* × K`, the linear
model of the one-jet space of `V`, has dimension `2 * finrank K V + 1`
(`Module.finrank_prod_dual_prod_self`).

Without freeness, rank is still additive on products over any ring with the rank-nullity
property, for instance any domain: the first projection `M × N → M` is onto with kernel `N`
(`Module.rank_prod_of_hasRankNullity`). For modules of finite rank this gives the same formula
for `finrank` (`Module.finrank_prod_of_hasRankNullity`).

The same formula holds for the product `p.prod q` of finite free submodules
(`Submodule.finrank_prod`).

A surjection `φ : K → A × B` of vector spaces with kernel `S` identifies `K ⧸ S` with `A × B`, so
`dim (K ⧸ S) = dim A + dim B` when `K ⧸ S` is finite dimensional
(`LinearMap.finrank_quotient_eq_finrank_add_finrank_of_surjective`).

Over a division ring, a plane in `P₁ × P₂` spanned by nonzero coordinate-axis vectors `(a, 0)`
and `(0, b)` with `a ∈ F₁ ↔ b ∈ F₂` meets the product subspace `F₁.prod F₂` in dimension `0` or
`2` (`Submodule.finrank_inf_prod_eq_zero_or_eq_two`).
-/

public section

namespace Module

variable (R M : Type*) [Semiring R] [StrongRankCondition R] [AddCommMonoid M] [Module R M]
  [Module.Free R M]

variable {R M} {M' : Type*} [AddCommMonoid M'] [Module R M'] [Module.Free R M'] {m n d : ℕ}

/-- If `M` and `M'` have dimensions `m + 1` and `n + 1`, where `(m + 1) + (n + 1) = d + 1`, then
`M × M'` has dimension `d + 1`. Both factors are finite because their dimensions are positive. -/
theorem finrank_prod_eq_succ (hM : finrank R M = m + 1) (hM' : finrank R M' = n + 1)
    (hd : m + 1 + (n + 1) = d + 1) : finrank R (M × M') = d + 1 := by
  have := finite_of_finrank_eq_succ hM
  have := finite_of_finrank_eq_succ hM'
  rw [Module.finrank_prod, hM, hM', hd]

section RankNullity

universe u

variable {R : Type*} [Ring R] (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [HasRankNullity.{u} R]

end RankNullity

end Module

namespace LinearMap

end LinearMap

namespace Submodule

open Module

section Prod

variable {R M M' : Type*} [Semiring R] [StrongRankCondition R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M']

end Prod

variable {K P₁ P₂ : Type*} [DivisionRing K] [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂]
  [Module K P₂]

end Submodule
