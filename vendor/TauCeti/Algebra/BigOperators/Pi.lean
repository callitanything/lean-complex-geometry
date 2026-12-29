/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/BigOperators/Pi.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Finite products and sums against `Pi.single`

A product `∏ j, f j ^ e j` whose exponent vector `e` is `Pi.single i a` is the single power
`f i ^ a`. For exponent vectors `α : ι → ℕ` over a finite type, this file records how the total
degree `∑ j, α j` controls the decomposition of `α` into unit vectors `Pi.single i 1`, and proves
an induction principle over the exponent vectors of a fixed degree `d`: starting from the pure
power `Pi.single i d`, every such vector is reached by moving one unit at a time from the
coordinate `i` to another coordinate.

## Main results

* `Function.Injective.extend_zero_eq_sum_single`: extending by zero along an injection from a
  finite type is the sum of the one-hot vectors of the values.
* `Finset.univ_prod_mulSingle_mulSingle`, `Finset.univ_sum_single_single`: double dependent product
  or sum of `Pi.mulSingle i (Pi.mulSingle j (f i j))` / `Pi.single i (Pi.single j (f i j))` equals
  `f`.
* `Fintype.prod_pow_pi_single`: `∏ j, f j ^ Pi.single i a j = f i ^ a`.
* `Fintype.sum_intCast_sub_pi_single_mul`: lowering the integer weight at `i` by `c` lowers
  `∑ j, χ j g j` by `c g i`.
* `Fintype.sum_add_pi_single_sq`: adding `a` at coordinate `j` changes `∑ i, f i ^ 2` by
  `2 a f j + a²`.
* `Pi.exists_eq_add_single_one`: an exponent vector with a positive `i`-th entry is `γ + e_i`.
* `Pi.eq_single_of_apply_eq_sum`: an exponent vector of degree `d` with `i`-th entry `d` is
  `Pi.single i d`.
* `Fintype.exists_ne_pos_of_apply_lt_sum`: an exponent vector whose `i`-th entry is less than its
  degree has another positive entry.
* `Pi.induction_on_single_of_sum_eq`: induction over the exponent vectors of degree `d`, starting
  from `Pi.single i d` and moving one unit at a time from the coordinate `i` to another coordinate.
* `Pi.monoidHomMulEquiv_symm_apply`: the inverse of `Pi.monoidHomMulEquiv` is `a ↦ ∏ i, ψ i (a i)`.
* `MonoidHom.existsUnique_forall_eq_prod_iff_ker_le`: a homomorphism out of a group factors
  uniquely as `g ↦ ∏ i, ψ i (f g i)` through a surjection `f` onto a finite product of commutative
  groups exactly when it kills the kernel of `f`; `MonoidHom.eq_of_forall_prod_eq`: such a family
  `ψ` is determined by its products.
* `TauCeti.multiIndex_induction_add_single`: induction on exponent vectors by adding unit vectors.
* `TauCeti.sum_abs_eq_one_iff`: an integer vector of `ℓ¹` norm `1` is `± Pi.single i 1`.
* `TauCeti.sum_abs_pi_single_sub_pi_single`: the `ℓ¹` norm of `Pi.single i a - Pi.single j b`
  with `i ≠ j` is `|a| + |b|`.
-/

public section

open Finset

variable {ι : Type*}

/-- An exponent vector with a positive `i`-th entry is of the form `γ + e_i`. -/
theorem Pi.exists_eq_add_single_one [DecidableEq ι] {β : ι → ℕ} {i : ι} (h : 0 < β i) :
    ∃ γ : ι → ℕ, β = γ + Pi.single i 1 := by
  refine ⟨Function.update β i (β i - 1), funext fun k ↦ ?_⟩
  by_cases hk : k = i
  · subst hk; simp; omega
  · simp [hk]

namespace MonoidHom

variable {G M : Type*} {A : ι → Type*} [Fintype ι] [CommMonoid M]

end MonoidHom

namespace TauCeti

/-- **Induction on multi-indices.** To prove a property of every multi-index `α : ι → ℕ`, it
suffices to prove it for `0` and to show that it passes from `α` to `α + eᵢ`. -/
@[elab_as_elim]
theorem multiIndex_induction_add_single [Finite ι] [DecidableEq ι] {P : (ι → ℕ) → Prop}
    (zero : P 0) (add_single : ∀ α i, P α → P (α + Pi.single i 1)) (α : ι → ℕ) : P α := by
  have := Fintype.ofFinite ι
  induction h : ∑ i, α i generalizing α with
  | zero =>
    obtain rfl : α = 0 := funext fun i ↦ (sum_eq_zero_iff.1 h) i (mem_univ i)
    exact zero
  | succ n ih =>
    obtain ⟨i, hi⟩ : ∃ i, 0 < α i := by
      by_contra! h'
      simp [Nat.le_zero.mp (h' _)] at h
    obtain ⟨β, rfl⟩ := Pi.exists_eq_add_single_one hi
    refine add_single β i (ih β ?_)
    simpa [sum_add_distrib] using h

end TauCeti
