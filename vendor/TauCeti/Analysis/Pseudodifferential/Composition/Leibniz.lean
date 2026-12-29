/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/Composition/Leibniz.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology

/-!
# Symbol estimates from the Leibniz rules

This file proves two induction principles for functions of two symbols `a` (of order `m'`) and `b`
(of order `m`) that satisfy the Leibniz rules `∂(F a b) = F (∂a) b + F a (∂b)` for position and
frequency derivatives, where each frequency derivative lowers the order of one factor by one:

* `TauCeti.Symbol.exists_norm_mixedDeriv_le_of_leibniz`: if `F a b` satisfies a zero-derivative
  bound `C ⟨ξ⟩ ^ (m' + m - s)` for positions in a set `K` (uniformly over an index family of right
  factors), then every mixed derivative `∂_x^α ∂_ξ^β (F a b)` satisfies the order-`m' + m - s`
  symbol estimate on `K`.
* `TauCeti.Symbol.exists_seminorm_le_of_leibniz`: the quantitative bilinear seminorm form: if the
  seminorm without derivatives `p_{L,[],[]}(B a b)` is bounded by a constant times a finite sum of
  seminorms of `a` on `L` times a finite sum of seminorms of `b` on `K` (for `b` vanishing outside
  `K`), then so is every seminorm `p_{L,α,β}(B a b)`.

These are used for the composition symbol `a # b`
(`TauCeti.Analysis.Pseudodifferential.Composition.Basic`), the remainders of its asymptotic
expansion (`TauCeti.Analysis.Pseudodifferential.Composition.Expansion`), the continuity of both
(`TauCeti.Analysis.Pseudodifferential.Composition.Continuity`), and the uniform composition symbol
(`TauCeti.Analysis.Pseudodifferential.Composition.Uniform.Sharp`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.8.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (2.5)–(2.7).
-/

public section

noncomputable section

open TopologicalSpace (Compacts)
open scoped ContDiff

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- **Symbol estimates from the Leibniz rules.** Let `F a b hb i` be smooth functions of the
position and the frequency, indexed by a symbol `a` of order `m'`, a family `b` of symbols of
order `m` satisfying a predicate `Q` and a member `i` of the family, which satisfy the Leibniz
rules `∂ (F a b) = F (∂a) b + F a (∂b)` for the position and the frequency derivatives. Let `P` be
a predicate on the symbols `a`, and let `P` and `Q` be stable under the position and frequency
derivatives. If for every `a` with `P a` and every `b` with `Q b` the members are bounded by
`C ⟨ξ⟩ ^ (m' + m - s)` for positions in a set `K`, with `C` independent of `i`, then so is every
mixed derivative `∂_x^α ∂_ξ^β (F a b)`, with the weight `⟨ξ⟩ ^ (m' + m - s - |β|)`: each frequency
derivative falls on one of the two symbols and lowers its order by one.

For a single symbol `b` with compact spatial support, take for `ι` the unit type. Taking `P`
trivial and `K` compact gives the local symbol estimates, and taking for `P` the estimates uniform
in the position (`Symbol.IsUniform`) and `K = univ` gives uniform ones. -/
theorem exists_norm_mixedDeriv_le_of_leibniz {ι : Type*} (s : ℝ)
    (P : ∀ {m' : ℝ}, Symbol n W U m' → Prop)
    (hPspatial : ∀ {m' : ℝ} {a : Symbol n W U m'}, P a → ∀ j, P (spatialDeriv j a))
    (hPfrequency : ∀ {m' : ℝ} {a : Symbol n W U m'}, P a → ∀ j, P (frequencyDeriv j a))
    (Q : ∀ {m : ℝ}, (ι → Symbol n V W m) → Prop)
    (hQspatial : ∀ {m : ℝ} {b : ι → Symbol n V W m}, Q b → ∀ j, Q fun i ↦ spatialDeriv j (b i))
    (hQfrequency : ∀ {m : ℝ} {b : ι → Symbol n V W m}, Q b →
      ∀ j, Q fun i ↦ frequencyDeriv j (b i))
    (F : ∀ {m m' : ℝ}, Symbol n W U m' → (b : ι → Symbol n V W m) → Q b → ι →
      CoordinateSpace n × CoordinateSpace n → V →L[ℂ] U)
    (hF : ∀ {m m' : ℝ} (a : Symbol n W U m') {b : ι → Symbol n V W m} (hb : Q b) (i : ι),
      ContDiff ℝ ∞ (F a b hb i))
    (hspatial : ∀ {m m' : ℝ} (a : Symbol n W U m') {b : ι → Symbol n V W m} (hb : Q b)
      (j : Fin n) (i : ι) (x ξ : CoordinateSpace n),
        coordinateDeriv [j] (fun y ↦ F a b hb i (y, ξ)) x =
          F (spatialDeriv j a) b hb i (x, ξ) + F a _ (hQspatial hb j) i (x, ξ))
    (hfrequency : ∀ {m m' : ℝ} (a : Symbol n W U m') {b : ι → Symbol n V W m} (hb : Q b)
      (j : Fin n) (i : ι) (x ξ : CoordinateSpace n),
        coordinateDeriv [j] (fun η ↦ F a b hb i (x, η)) ξ =
          F (frequencyDeriv j a) b hb i (x, ξ) + F a _ (hQfrequency hb j) i (x, ξ))
    {K : Set (CoordinateSpace n)}
    (hbound : ∀ {m m' : ℝ} (a : Symbol n W U m'), P a → ∀ {b : ι → Symbol n V W m} (hb : Q b),
        ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ∀ ξ,
          ‖F a b hb i (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - s) / 2))
    (a : Symbol n W U m') (ha : P a) {b : ι → Symbol n V W m} (hb : Q b)
    (α β : List (Fin n)) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (F a b hb i) x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' + m - s - β.length) / 2) := by
  obtain ⟨D, hD⟩ : ∃ D, α.length + β.length = D := ⟨_, rfl⟩
  induction D generalizing m m' α β with
  | zero =>
    obtain ⟨rfl, rfl⟩ : α = [] ∧ β = [] := by
      simpa [List.length_eq_zero_iff] using hD
    obtain ⟨C, hC0, hC⟩ := hbound a ha hb
    exact ⟨C, hC0, fun i x hx ξ ↦ by simpa using hC i x hx ξ⟩
  | succ D ih =>
    rcases List.eq_nil_or_concat' β with rfl | ⟨β', j, rfl⟩
    · rcases List.eq_nil_or_concat' α with rfl | ⟨α', j, rfl⟩
      · simp at hD
      · obtain ⟨C₁, hC₁0, hC₁⟩ := ih (spatialDeriv j a) (hPspatial ha j) hb α' []
          (by simpa using hD)
        obtain ⟨C₂, hC₂0, hC₂⟩ := ih a ha (hQspatial hb j) α' [] (by simpa using hD)
        refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun i x hx ξ ↦ ?_⟩
        have hfun : (fun q : CoordinateSpace n × CoordinateSpace n ↦
            coordinateDeriv [j] (fun y ↦ F a b hb i (y, q.2)) q.1) =
              F (spatialDeriv j a) b hb i + F a _ (hQspatial hb j) i :=
          funext fun q ↦ hspatial a hb j i q.1 q.2
        rw [← mixedDeriv_coordinateDeriv_fst (hF a hb i), hfun]
        exact norm_mixedDeriv_add_le (hF _ hb i) (hF a _ i) (hC₁ i x hx ξ) (hC₂ i x hx ξ)
    · have hlen : α.length + β'.length = D := by
        simp only [List.length_append, List.length_singleton] at hD
        omega
      obtain ⟨C₁, hC₁0, hC₁⟩ := ih (frequencyDeriv j a) (hPfrequency ha j) hb α β' hlen
      obtain ⟨C₂, hC₂0, hC₂⟩ := ih a ha (hQfrequency hb j) α β' hlen
      refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun i x hx ξ ↦ ?_⟩
      have hfun : (fun q : CoordinateSpace n × CoordinateSpace n ↦
          coordinateDeriv [j] (fun η ↦ F a b hb i (q.1, η)) q.2) =
            F (frequencyDeriv j a) b hb i + F a _ (hQfrequency hb j) i :=
        funext fun q ↦ hfrequency a hb j i q.1 q.2
      have e₁ : (m' - 1 + m - s - β'.length) / 2 = (m' + m - s - (β' ++ [j]).length) / 2 := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        ring
      have e₂ : (m' + (m - 1) - s - β'.length) / 2 = (m' + m - s - (β' ++ [j]).length) / 2 := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        ring
      have h₁ := hC₁ i x hx ξ
      have h₂ := hC₂ i x hx ξ
      rw [e₁] at h₁
      rw [e₂] at h₂
      rw [← mixedDeriv_coordinateDeriv_snd, hfun]
      exact norm_mixedDeriv_add_le (hF _ hb i) (hF a _ i) h₁ h₂

end Symbol

end TauCeti
