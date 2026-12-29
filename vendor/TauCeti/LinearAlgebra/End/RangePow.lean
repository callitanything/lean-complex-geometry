/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/End/RangePow.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Group.Semiconj

/-!
# Stabilising ranges of iterates

Once the decreasing chain `range f ⊇ range f² ⊇ ⋯` of an endomorphism `f` stops at stage `n`, the
kernel and the range of `f ^ n` together span the module. This is the case `g = f ^ n` of the
fact that the kernel and the range of any endomorphism `g` with `range (g ^ 2) = range g` together
span the module. Unlike Mathlib's `LinearMap.eventually_codisjoint_ker_pow_range_pow`, no Artinian
hypothesis is needed: it only serves to make the chain stop. If the kernel chain has also
stopped, the endomorphism restricts to a bijection on the stable range, giving the invertible
part of the Fitting splitting without finite-length assumptions.
If the stable kernel is finite dimensional and complementary to the stable range, then
`LinearMap.finrank_quotient_range_eq_finrank_ker_of_isCompl_pow` identifies the kernel and
cokernel dimensions without requiring the whole space to be finite dimensional.

For linear maps `i : N →ₗ[R] M` and `q : M →ₗ[R] N`, surjectivity of `q.comp i` makes the kernel
and range of `i.comp q` codisjoint (`LinearMap.codisjoint_ker_range_comp_of_surjective`), and
bijectivity makes them complementary (`LinearMap.isCompl_ker_range_comp_of_bijective`).
-/

public section

namespace LinearMap

variable {R M : Type*}

section AddCommMonoid

variable [Semiring R] [AddCommMonoid M] [Module R M] {f : Module.End R M} {n : ℕ}

/-- If the range of `f ^ (n + 1)` equals that of `f ^ n`, the ranges of all higher powers of `f`
equal it too. -/
theorem range_pow_add_eq_of_range_pow_succ_eq (h : range (f ^ (n + 1)) = range (f ^ n)) (m : ℕ) :
    range (f ^ (n + m)) = range (f ^ n) := by
  have hrec : ∀ k, range (f ^ (k + 1)) = (range (f ^ k)).map f := fun k => by
    rw [pow_succ', Module.End.mul_eq_comp, range_comp]
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc, hrec, ih, ← hrec, h]

end AddCommMonoid

section AddCommGroup

variable {N : Type*} [Semiring R] [AddCommGroup M] [Module R M] {f : Module.End R M} {n : ℕ}

/-- If the range of `f ^ 2` equals that of `f`, the kernel and the range of `f` together span the
module. -/
theorem codisjoint_ker_range_of_range_sq_eq (h : range (f ^ 2) = range f) :
    Codisjoint (ker f) (range f) := by
  refine Submodule.codisjoint_iff_exists_add_eq.mpr fun x => ?_
  obtain ⟨z, hz⟩ : f x ∈ range (f ^ 2) := h ▸ mem_range_self f x
  rw [sq, mul_apply_eq_comp] at hz
  exact ⟨x - f z, f z, by simp [hz], mem_range_self f z, sub_add_cancel x _⟩

/-- If the range of `f ^ (n + 1)` equals that of `f ^ n`, the kernel and the range of `f ^ n`
together span the module. -/
theorem codisjoint_ker_pow_range_pow_of_range_pow_succ_eq
    (h : range (f ^ (n + 1)) = range (f ^ n)) :
    Codisjoint (ker (f ^ n)) (range (f ^ n)) :=
  codisjoint_ker_range_of_range_sq_eq <| by
    rw [← pow_mul, mul_two, range_pow_add_eq_of_range_pow_succ_eq h]

end AddCommGroup

section Ring

variable [Ring R] [AddCommGroup M] [Module R M]

end Ring

end LinearMap

end
