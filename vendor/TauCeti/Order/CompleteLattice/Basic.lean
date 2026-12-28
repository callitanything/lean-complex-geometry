/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Order/CompleteLattice/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Range

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Basic

/-!
# Suprema and infima in complete lattices

This file adds supremum and infimum identities for complete lattices that are not in Mathlib.

## Main declarations

* `TauCeti.iSup_comp_ne_top`: a supremum different from `⊤` stays different from `⊤` along any
  reindexing, for instance along a subsequence.
* `TauCeti.iSup_fin_succ`: a supremum over `Fin (n + 1)` splits into its first member and the
  supremum of its tail.
* `TauCeti.iInf_ne_fin_two`: an infimum over the indices `j ≠ i` of `Fin 2` is the value at the
  other index `i.rev`.
* `TauCeti.iSup_int_eq_sup_pos_mul_sup_zero_sup_pos_mul_neg`: for `c ≠ 0`, a supremum over
  the integers splits by the sign of `n * c` into the parts with `n * c` positive, `n = 0`, and
  `n * c` negative.
* `TauCeti.iSup_mul_add_eq_iSup`: for `k ≠ 0`, a supremum over `ℕ` is the supremum of its `k`
  subsequences along the residues modulo `k`.
* `TauCeti.biSup_Iic_ite_tsub_eq_biSup_Icc`: reversing the indices up to `m` turns a supremum
  over `k ≤ m - n` into one over `i ∈ [n, m]`.
* `TauCeti.biSup_Ici_eq_biSup_Icc`: a supremum over `i ≥ k` of a family vanishing above `m` is
  the supremum over `i ∈ [k, m]`.
* `TauCeti.iInf_mem_range_succ_eq_iInf`: for a family with `S j₀ ≤ S j` for all `j ≥ j₀`, the
  infimum of the first `j₀ + 1` members is the infimum of all members.
-/

public section

namespace TauCeti

/-- A supremum over `ℕ` is the supremum, over the residues `r` modulo `k ≠ 0`, of its subsequences
`n ↦ f (k * n + r)`. -/
theorem iSup_mul_add_eq_iSup {α : Type*} [CompleteLattice α] {k : ℕ} (hk : k ≠ 0) (f : ℕ → α) :
    ⨆ (r : Fin k) (n : ℕ), f (k * n + r) = ⨆ n, f n := by
  refine le_antisymm (iSup₂_le fun r n ↦ le_iSup f _) (iSup_le fun n ↦ ?_)
  -- `n = k * (n / k) + n % k`, with `n % k < k`.
  exact le_iSup₂_of_le (⟨n % k, Nat.mod_lt n (Nat.pos_of_ne_zero hk)⟩ : Fin k) (n / k)
    (by rw [Fin.val_mk, Nat.div_add_mod])

end TauCeti
