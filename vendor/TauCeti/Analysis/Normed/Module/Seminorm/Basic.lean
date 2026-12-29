/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/Seminorm/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Basic lemmas for seminorms

This file collects basic lemmas for `Seminorm` complementing Mathlib:

* `Seminorm.norm_toSeminormedAddCommGroup`: the norm of the seminormed additive commutative
  group induced by a seminorm agrees with evaluating the seminorm.
* `Seminorm.sSup_of_not_bddAbove` and `Seminorm.iSup_of_not_bddAbove`: Mathlib's supremum of a set
  of seminorms is the pointwise supremum when the set is bounded above (`Seminorm.sSup_apply`),
  and the junk value `⊥` otherwise (after `Real.sSup_of_not_bddAbove` and
  `Real.iSup_of_not_bddAbove`).
* `Seminorm.mul_norm_add_le_smul_add_apply`: how two weighted bounds `w ‖g‖ ≤ K p₁ u` and
  `w ‖c‖ ≤ p₂ u` combine into a bound of `w ‖g + c‖` by the single seminorm `K • p₁ + p₂`,
  the step that turns estimates of the parts of a sum into a continuous seminorm.
* `Seminorm.apply_sum_sum_le`: a seminorm of a double sum over a finite type `ι` whose terms are
  at most `B` is at most `(card ι)² B`.
-/

public section

namespace Seminorm

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The supremum of a set of seminorms that is not bounded above is the junk value `⊥`. -/
protected theorem sSup_of_not_bddAbove {s : Set (Seminorm 𝕜 E)} (hs : ¬BddAbove s) :
    sSup s = ⊥ :=
  dite_eq_right fun h => (hs (Seminorm.bddAbove_iff.2 h)).elim

/-- The supremum of a family of seminorms that is not bounded above is the junk value `⊥`. -/
protected theorem iSup_of_not_bddAbove {ι : Sort*} {p : ι → Seminorm 𝕜 E}
    (hp : ¬BddAbove (Set.range p)) : ⨆ i, p i = ⊥ :=
  Seminorm.sSup_of_not_bddAbove hp

end Seminorm
