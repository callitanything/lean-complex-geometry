/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/ContDiff/SymbolClass/Global.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Global symbol classes `S^m`

For a real order `m`, a map `a : E → F` on a real normed space is a **global symbol of order `m`**
(`TauCeti.IsGlobalSymbol m a`) when it is smooth and each of the **symbol seminorms**

`‖a‖_{m,k} = sup_ξ ⟨ξ⟩ ^ (k - m) ‖D^k a(ξ)‖`, `⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`,

(`TauCeti.symbolSeminorm m k a`, valued in `ℝ≥0∞`) is finite: every derivative of order `k` is
bounded by a multiple of `⟨ξ⟩ ^ (m - k)` on the whole space. These are the symbols of type
`(1, 0)` that do not depend on a position variable, the classes `S^m` of Fourier multipliers and
of the symbols that are quantized by a representation of a Lie group, in which `E` is the dual
of the Lie algebra. Unlike `TauCeti.IsSymbolAtInfinity`, the bounds are asked for at every
point and are measured by seminorms, so that the operations below are continuous.

## Main results

* `TauCeti.isGlobalSymbol_iff`: the class in terms of explicit constants `C_k`;
* `TauCeti.symbolSeminorm_antitone`, `TauCeti.IsGlobalSymbol.mono`: `S^m ⊆ S^n` for `m ≤ n`, with
  no larger seminorms;
* `TauCeti.symbolSeminorm_fderiv`, `TauCeti.symbolSeminorm_iteratedFDeriv`,
  `TauCeti.IsGlobalSymbol.fderiv`, `TauCeti.IsGlobalSymbol.iteratedFDeriv`: a derivative of
  degree `r` maps `S^m` to `S^(m - r)`, isometrically for the seminorms;
* `TauCeti.symbolSeminorm_bilinear_le`, `TauCeti.IsGlobalSymbol.bilinear`: for a continuous
  bilinear map `B`, `(a, b) ↦ B (a ·) (b ·)` maps `S^m × S^n` to `S^(m + n)`, with the Leibniz bound
  on the seminorms; in particular pointwise products add orders (`TauCeti.IsGlobalSymbol.mul`);
* `TauCeti.forall_isGlobalSymbol_iff`: `⋂_m S^m` is Mathlib's Schwartz space, and
  `SchwartzMap.seminorm_le_toReal_symbolSeminorm`, `SchwartzMap.symbolSeminorm_le_seminorm` compare
  the two families of seminorms, so that the topologies agree;
* `TauCeti.symbolSeminorm_comp_smul_le`: rescaling `a ↦ a (h • ·)` with `|h| ≤ 1` does not
  increase the seminorms of order `m ≥ 0`, because `|h| ⟨ξ⟩ ≤ ⟨h ξ⟩` and `⟨h ξ⟩ ≤ ⟨ξ⟩`;
* examples: constants (`TauCeti.isGlobalSymbol_const`) have order `0` and, in positive dimension,
  no negative order (`TauCeti.not_isGlobalSymbol_const`); continuous linear maps have order `1`
  (`ContinuousLinearMap.isGlobalSymbol`); `(1 + ‖ξ‖ ^ 2) ^ (s / 2)` has order `s`
  (`TauCeti.isGlobalSymbol_one_add_norm_sq_rpow`).

The semiclassical families `S^m_δ`, with constants uniform in a parameter `h`, are in
`TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Semiclassical`.

## References

* P. D. Nelson and A. Venkatesh, *The orbit method and analysis of automorphic forms*,
  Acta Math. 226 (2021), Definition 4.1 and §§4.3–4.5.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Definition 18.1.1.
-/

public section

open Finset
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace TauCeti

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-! ### The symbol seminorms -/

/-- The **symbol seminorm** `‖a‖_{m,k} = sup_ξ ⟨ξ⟩ ^ (k - m) ‖D^k a(ξ)‖` of order `m` and degree
`k`, where `⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`; it is `∞` when the supremum is unbounded. -/
noncomputable def symbolSeminorm (m : ℝ) (k : ℕ) (a : E → F) : ℝ≥0∞ :=
  ⨆ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖)

variable {m n : ℝ} {k : ℕ} {a : E → F} {b : E → G}

theorem ofReal_le_symbolSeminorm (m : ℝ) (k : ℕ) (a : E → F) (ξ : E) :
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖) ≤
      symbolSeminorm m k a :=
  le_iSup (fun ξ : E ↦ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) *
    ‖iteratedFDeriv ℝ k a ξ‖)) ξ

theorem symbolSeminorm_le_iff {c : ℝ≥0∞} :
    symbolSeminorm m k a ≤ c ↔
      ∀ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖) ≤ c :=
  iSup_le_iff

theorem symbolSeminorm_le_ofReal {C : ℝ}
    (h : ∀ ξ, (1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖ ≤ C) :
    symbolSeminorm m k a ≤ ENNReal.ofReal C :=
  symbolSeminorm_le_iff.2 fun ξ ↦ ENNReal.ofReal_le_ofReal (h ξ)

/-- A pointwise bound `‖D^k a(ξ)‖ ≤ C ⟨ξ⟩ ^ (m - k)` bounds the seminorm `‖a‖_{m,k}` by `C`. -/
theorem symbolSeminorm_le_ofReal_of_norm_le {C : ℝ}
    (h : ∀ ξ, ‖iteratedFDeriv ℝ k a ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2)) :
    symbolSeminorm m k a ≤ ENNReal.ofReal C := by
  refine symbolSeminorm_le_ofReal fun ξ ↦ ?_
  calc (1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖
      ≤ (1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * (C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2)) := by
        gcongr
        exact h ξ
    _ = C := by
        rw [mul_left_comm, ← neg_sub m, one_add_norm_sq_rpow_neg_mul_rpow, mul_one]

/-- A finite seminorm `‖a‖_{m,k}` gives the pointwise bound
`‖D^k a(ξ)‖ ≤ ‖a‖_{m,k} ⟨ξ⟩ ^ (m - k)`. -/
theorem norm_iteratedFDeriv_le_toReal_symbolSeminorm (h : symbolSeminorm m k a ≠ ⊤) (ξ : E) :
    ‖iteratedFDeriv ℝ k a ξ‖ ≤ (symbolSeminorm m k a).toReal * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) := by
  have hle : (1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖ ≤
      (symbolSeminorm m k a).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal h).1 (ofReal_le_symbolSeminorm m k a ξ)
  calc ‖iteratedFDeriv ℝ k a ξ‖
      = (1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖ *
          (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) := by
        rw [mul_comm _ ‖_‖, mul_assoc, ← neg_sub m, one_add_norm_sq_rpow_neg_mul_rpow, mul_one]
    _ ≤ (symbolSeminorm m k a).toReal * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) := by
        gcongr

/-- The seminorm `‖a‖_{m,k}` is finite exactly when `‖D^k a(ξ)‖ ≤ C ⟨ξ⟩ ^ (m - k)` for some
constant `C`. -/
theorem symbolSeminorm_ne_top_iff :
    symbolSeminorm m k a ≠ ⊤ ↔
      ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k a ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) :=
  ⟨fun h ↦ ⟨_, norm_iteratedFDeriv_le_toReal_symbolSeminorm h⟩, fun ⟨_, hC⟩ ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (symbolSeminorm_le_ofReal_of_norm_le hC)⟩

/-! ### The class `S^m` -/

/-- A map `a : E → F` is a **global symbol of order `m`**, `a ∈ S^m`, if it is smooth and all of
its symbol seminorms `‖a‖_{m,k} = sup_ξ ⟨ξ⟩ ^ (k - m) ‖D^k a(ξ)‖` are finite. -/
def IsGlobalSymbol (m : ℝ) (a : E → F) : Prop :=
  ContDiff ℝ ∞ a ∧ ∀ k : ℕ, symbolSeminorm m k a ≠ ⊤

theorem isGlobalSymbol_def :
    IsGlobalSymbol m a ↔ ContDiff ℝ ∞ a ∧ ∀ k : ℕ, symbolSeminorm m k a ≠ ⊤ :=
  Iff.rfl

/-- A map is a global symbol of order `m` exactly when it is smooth and satisfies the estimates
`‖D^k a(ξ)‖ ≤ C_k ⟨ξ⟩ ^ (m - k)` for every `k`. -/
theorem isGlobalSymbol_iff :
    IsGlobalSymbol m a ↔ ContDiff ℝ ∞ a ∧
      ∀ k : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k a ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) := by
  simp only [isGlobalSymbol_def, symbolSeminorm_ne_top_iff]

namespace IsGlobalSymbol

end IsGlobalSymbol

/-- A continuous linear map is a symbol of order `1`. -/
theorem _root_.ContinuousLinearMap.isGlobalSymbol (L : E →L[ℝ] F) : IsGlobalSymbol 1 L :=
  isGlobalSymbol_iff.2 ⟨L.contDiff, fun k ↦ ⟨‖L‖, L.norm_iteratedFDeriv_le_one_add_norm_sq_rpow k⟩⟩

namespace IsGlobalSymbol

end IsGlobalSymbol

/-! ### Rescaling -/

end TauCeti

/-! ### Schwartz functions -/

namespace SchwartzMap

open TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

end SchwartzMap

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

end TauCeti
