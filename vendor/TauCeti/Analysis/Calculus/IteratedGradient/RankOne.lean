/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/IteratedGradient/RankOne.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.IteratedGradient.Contraction
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Rank-one iterated gradients and orthonormal basis expansion

Every `G : TauCeti.IteratedGradient E k` over a finite-dimensional real inner product space expands
along an orthonormal basis into rank-one iterated gradients `TauCeti.IteratedGradient.rankOne`
weighted by the tuple evaluation functionals `TauCeti.IteratedGradient.evalTupleL`
(`TauCeti.IteratedGradient.eq_sum_evalTupleL_rankOne`).
-/

public section

noncomputable section

namespace TauCeti.IteratedGradient

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluate an iterated gradient successively on `v k, …, v 1` and pair with `v 0`. -/
def evalTupleL : (k : ℕ) → (Fin (k + 1) → E) → IteratedGradient E k →L[ℝ] ℝ
  | 0, v => innerSL ℝ (v 0)
  | k + 1, v => (evalTupleL k (Fin.init v)).comp
      (ContinuousLinearMap.apply ℝ (IteratedGradient E k) (v (Fin.last (k + 1))))

@[simp] theorem evalTupleL_zero (v : Fin 1 → E) : evalTupleL 0 v = innerSL ℝ (v 0) := (rfl)

@[simp] theorem evalTupleL_succ (k : ℕ) (v : Fin (k + 2) → E) :
    evalTupleL (k + 1) v = (evalTupleL k (Fin.init v)).comp
      (ContinuousLinearMap.apply ℝ (IteratedGradient E k) (v (Fin.last (k + 1)))) := (rfl)

end TauCeti.IteratedGradient
