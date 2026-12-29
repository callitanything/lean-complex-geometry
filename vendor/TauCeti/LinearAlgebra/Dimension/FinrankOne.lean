/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/Dimension/FinrankOne.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Ray
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Spanning vectors and linear relations in a one-dimensional space

In a one-dimensional vector space over a division ring, a single vector spans exactly when it is
nonzero (`TauCeti.span_singleton_eq_top_iff_ne_zero_of_finrank_eq_one`), and any two vectors
satisfy a nontrivial linear relation (`TauCeti.exists_smul_add_smul_eq_zero_of_finrank_eq_one`).
Any two nonzero vectors differ by a unit (`TauCeti.exists_units_smul_eq_of_finrank_eq_one`). A
nonzero functional on such a space vanishes at no nonzero vector
(`TauCeti.apply_ne_zero_of_finrank_eq_one`).

Over a linearly ordered field, a one-dimensional space is a line with two open half-lines. A
predicate `P` whose members are nonzero and pairwise positive multiples of each other cannot hold
for both `x` and `-x` (`TauCeti.not_neg_of_exists_pos_smul_eq`); if it is moreover closed under
positive scaling and holds for one nonzero vector, then it holds for `x` or `-x` for every nonzero
`x` (`TauCeti.or_neg_of_finrank_eq_one`). Two functionals positive at the same vector are positive
multiples of each other (`TauCeti.exists_pos_smul_eq_of_apply_pos_of_finrank_eq_one`).

Conversely, a nontrivial space that is not one-dimensional has rank greater than `1`
(`TauCeti.one_lt_rank_of_finrank_ne_one`).
-/

public section

open Module (finrank)

namespace TauCeti

/-- Any two vectors of a one-dimensional vector space satisfy a nontrivial linear relation. -/
theorem exists_smul_add_smul_eq_zero_of_finrank_eq_one {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : finrank K V = 1) (x y : V) :
    ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y = 0 := by
  have : Module.Finite K V := Module.finite_of_finrank_eq_succ hV
  have hxy : ¬LinearIndependent K ![x, y] := fun h ↦ by
    simpa [hV] using h.fintype_card_le_finrank
  simp only [LinearIndependent.pair_iff, not_forall, not_and_or] at hxy
  obtain ⟨a, b, h, hab⟩ := hxy
  exact ⟨a, b, hab, h⟩

section HalfLine

variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] {P : M → Prop}

end HalfLine

end TauCeti
