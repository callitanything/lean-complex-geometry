/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/Composition/SharpTerm.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Comp
import TauCeti.Analysis.Calculus.CoordinateDeriv.Locality

/-!
# Formal terms of symbol composition

Let `a` and `b` be symbols of orders `m'` and `m` with composable operator values. Summing over
words `w = [j₁, …, j_k]` of coordinate indices absorbs the multinomial coefficients, so the term
of order `m' + m - k` in their formal composition is

`TauCeti.Symbol.sharpTerm a b k = ((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w b`

(`TauCeti.Symbol.coefficient_sharpTerm`). It is defined for arbitrary symbols `a`, `b` by the
recursion `sharpTerm a b (k + 1) = (-i / (k + 1)) ∑ⱼ sharpTerm (∂_{ξⱼ} a) (∂_{xⱼ} b) k`, starting
from the pointwise composition `sharpTerm a b 0 = a ∘ b`, and it satisfies the Leibniz rules in
the position and the frequency.

When `W` and `U` are complete and `b` has compact spatial support,
`TauCeti.Analysis.Pseudodifferential.Composition.Expansion` identifies the analytic composition
symbol as an asymptotic sum of these formal terms (`TauCeti.Symbol.isAsymptoticSum_sharp`).

## Main results

* `TauCeti.Symbol.sharpTerm`: the formal composition terms, with their closed form
  `TauCeti.Symbol.coefficient_sharpTerm`, the first correction term
  `TauCeti.Symbol.coefficient_sharpTerm_one` (`-i ∑ⱼ ∂_{ξⱼ} a ∘ ∂_{xⱼ} b`) and the Leibniz rules
  `TauCeti.Symbol.spatialDeriv_sharpTerm` and `TauCeti.Symbol.coefficient_frequencyDeriv_sharpTerm`.
  Their coefficients depend only on the coefficient functions of the two symbols
  (`TauCeti.Symbol.coefficient_sharpTerm_congr`) and are linear in each factor, even for
  combinations of symbols of different orders (`TauCeti.Symbol.coefficient_sharpTerm_eq_sum_left`
  and its companions). At `(x, ξ)` the left factor enters through frequency derivatives of the
  slice `a(x, ·)` at `ξ`, and the right factor through position derivatives of the germ of
  `b(·, ξ)` at `x` (`TauCeti.Symbol.coefficient_sharpTerm_congr_left`,
  `TauCeti.Symbol.coefficient_sharpTerm_congr_of_eventually`). Multiplication of the left factor
  by a spatial cutoff localizes each term
  (`TauCeti.Symbol.coefficient_sharpTerm_of_eq_smul_of_eventuallyEq`). The terms of positive
  index vanish at `(x, ξ)` when `a(x, ·)` is constant near `ξ` or `b(·, ξ)` is constant
  near `x`
  (`TauCeti.Symbol.coefficient_sharpTerm_eq_zero_of_eventuallyEq`). For a constant symbol
  only the pointwise composition survives (`TauCeti.Symbol.const_sharpTerm_succ`,
  `TauCeti.Symbol.sharpTerm_const_succ`), and on the right this holds for every symbol that does
  not depend on the position (`TauCeti.Symbol.sharpTerm_succ_eq_zero_of_spatialDeriv_eq_zero`).
  For a multiplication symbol `Ψ` on the right the terms are
  `((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w Ψ` (`TauCeti.Symbol.coefficient_sharpTerm_ofSpatial`).
* `TauCeti.Symbol.sharpTerm_eq_zero_of_mixedDeriv_nil_eq_zero`: if all frequency derivatives
  of `a` of order `N` vanish, then `sharpTerm a b k = 0` for every `k ≥ N`.
* `TauCeti.Symbol.IsUniform.sharpTerm`: if the estimates for both symbols are uniform in the
  position, then each formal term also satisfies uniform estimates.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.8.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (2.5)–(2.7).
-/

public section

noncomputable section

open scoped ContDiff Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- The formal composition term of order `m' + m - k` for symbols `a` and `b`. Its coefficient is
`((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w b` (`coefficient_sharpTerm`). The recursion starts
with the pointwise composition `sharpTerm a b 0 = a ∘ b` and differentiates `a` in frequency
and `b` in position at each step. See `TauCeti.Symbol.isAsymptoticSum_sharp` in
`TauCeti.Analysis.Pseudodifferential.Composition.Expansion` for the analytic identification. -/
def sharpTerm : {m m' : ℝ} → Symbol n W U m' → Symbol n V W m → (k : ℕ) →
    Symbol n V U (m' + m - k)
  | _, _, a, b, 0 => inclusion (by simp) (a.comp b)
  | _, _, a, b, k + 1 => inclusion (by push_cast; linarith)
      ((-Complex.I / (k + 1)) • ∑ j, sharpTerm (frequencyDeriv j a) (spatialDeriv j b) k)

theorem sharpTerm_zero (a : Symbol n W U m') (b : Symbol n V W m) :
    a.sharpTerm b 0 = inclusion (by simp) (a.comp b) := by
  rw [sharpTerm]

theorem sharpTerm_succ (a : Symbol n W U m') (b : Symbol n V W m) (k : ℕ) :
    a.sharpTerm b (k + 1) = inclusion (by push_cast; linarith)
      ((-Complex.I / (k + 1)) • ∑ j, (frequencyDeriv j a).sharpTerm (spatialDeriv j b) k) := by
  rw [sharpTerm]

@[simp]
theorem coefficient_sharpTerm_zero (a : Symbol n W U m') (b : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (a.sharpTerm b 0).coefficient p = (a.coefficient p).comp (b.coefficient p) := by
  rw [sharpTerm_zero, coefficient_inclusion, coefficient_comp]

theorem coefficient_sharpTerm_succ (a : Symbol n W U m') (b : Symbol n V W m) (k : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (a.sharpTerm b (k + 1)).coefficient p = (-Complex.I / (k + 1)) •
      ∑ j, ((frequencyDeriv j a).sharpTerm (spatialDeriv j b) k).coefficient p := by
  simp [sharpTerm_succ]

/-- **The coefficients of the formal composition terms** are
`((-i)^k / k!) ∑_{|w| = k} ∂_ξ^w a ∘ ∂_x^w b`, the sum running over the words `w` of coordinate
indices of length `k`. Grouping the words by the multi-index they determine gives the familiar
form `∑_{|α| = k} (1 / α!) ∂_ξ^α a · D_x^α b` with `D_x = -i ∂_x`. -/
theorem coefficient_sharpTerm (a : Symbol n W U m') (b : Symbol n V W m) (k : ℕ)
    (x ξ : CoordinateSpace n) :
    (a.sharpTerm b k).coefficient (x, ξ) = ((-Complex.I) ^ k / k.factorial) •
      ∑ w : Fin k → Fin n, (mixedDeriv [] (List.ofFn w) a.coefficient x ξ).comp
        (mixedDeriv (List.ofFn w) [] b.coefficient x ξ) := by
  induction k generalizing m m' with
  | zero => simp
  | succ k ih =>
    rw [coefficient_sharpTerm_succ, ← (Fin.snocEquiv fun _ ↦ Fin n).sum_comp,
      Fintype.sum_prod_type]
    simp only [ih, mixedDeriv_frequencyDeriv, mixedDeriv_spatialDeriv, Finset.smul_sum, smul_smul,
      Fin.snocEquiv_apply, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last,
      List.concat_eq_append]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- **Position Leibniz rule for formal composition terms.** -/
theorem spatialDeriv_sharpTerm (l : Fin n) (a : Symbol n W U m') (b : Symbol n V W m) (k : ℕ) :
    spatialDeriv l (a.sharpTerm b k) =
      (spatialDeriv l a).sharpTerm b k + a.sharpTerm (spatialDeriv l b) k := by
  induction k generalizing m m' with
  | zero => simp [sharpTerm_zero, spatialDeriv_comp]
  | succ k ih =>
    simp only [sharpTerm_succ, spatialDeriv_inclusion, map_smul, map_sum, ← map_add, ← smul_add,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [ih, spatialDeriv_frequencyDeriv_comm, spatialDeriv_comm]

/-- **Frequency Leibniz rule for formal composition terms.** All three symbols have order
`m' + m - k - 1`. Differentiating the term or either factor gives different expressions for
this order in their type indices, so the identity is stated on coefficients. -/
theorem coefficient_frequencyDeriv_sharpTerm (l : Fin n) (a : Symbol n W U m')
    (b : Symbol n V W m) (k : ℕ) (p : CoordinateSpace n × CoordinateSpace n) :
    (frequencyDeriv l (a.sharpTerm b k)).coefficient p =
      ((frequencyDeriv l a).sharpTerm b k).coefficient p +
        (a.sharpTerm (frequencyDeriv l b) k).coefficient p := by
  induction k generalizing m m' with
  | zero => simp [sharpTerm_zero, frequencyDeriv_comp]
  | succ k ih =>
    simp only [sharpTerm_succ, frequencyDeriv_inclusion, map_smul, map_sum, coefficient_inclusion,
      coefficient_smul, coefficient_sum, Pi.smul_apply, Finset.sum_apply, ← smul_add,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [ih, frequencyDeriv_comm, spatialDeriv_frequencyDeriv_comm]

/-- A positive-index formal term vanishes at `(x, ξ)` if `a(x, ·)` is constant near `ξ` or
`b(·, ξ)` is constant near `x`. Each summand contains a positive-order frequency derivative
of `a` and a positive-order position derivative of `b`. -/
theorem coefficient_sharpTerm_eq_zero_of_eventuallyEq {a : Symbol n W U m'} {b : Symbol n V W m}
    {x ξ : CoordinateSpace n}
    (h : (fun η ↦ a.coefficient (x, η)) =ᶠ[𝓝 ξ] (fun _ ↦ a.coefficient (x, ξ)) ∨
      (fun y ↦ b.coefficient (y, ξ)) =ᶠ[𝓝 x] fun _ ↦ b.coefficient (x, ξ))
    {k : ℕ} (hk : k ≠ 0) : (a.sharpTerm b k).coefficient (x, ξ) = 0 := by
  rw [coefficient_sharpTerm, Finset.sum_eq_zero fun w _ ↦ ?_, smul_zero]
  have hw : List.ofFn w ≠ [] := by simpa using hk
  rcases h with ha | hb
  · rw [mixedDeriv_def, coordinateDeriv_nil, (ha.coordinateDeriv _).eq_of_nhds,
      coordinateDeriv_const _ hw, Pi.zero_apply, ContinuousLinearMap.zero_comp]
  · simp only [mixedDeriv_def (List.ofFn w) [], coordinateDeriv_nil]
    rw [(hb.coordinateDeriv _).eq_of_nhds, coordinateDeriv_const _ hw, Pi.zero_apply,
      ContinuousLinearMap.comp_zero]


end Symbol

end TauCeti
