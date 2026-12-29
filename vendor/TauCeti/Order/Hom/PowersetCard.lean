/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Order/Hom/PowersetCard.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Data.Fintype.Sort
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Hom.PowersetCard

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import TauCeti.Data.Finset.Sort
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Fixed-cardinality subsets of linear orders

This file collects enumerations of fixed-cardinality subsets through Mathlib's
`Set.powersetCard.ofFinEmbEquiv`, together with the sum and product formulas for its increasing
enumeration.

In a linear order, a two-element finite set is listed once as an increasing pair `a < b`
(`Set.powersetCard.ofLtPair`), and a three-element finite set is listed once as an increasing
triple `a < b < c` (`Set.powersetCard.ofLtTriple`), the cases `n = 2` and `n = 3` of Mathlib's
`Set.powersetCard.ofFinEmbEquiv`. They identify `{p : I × I // p.1 < p.2}` with
`Set.powersetCard I 2` and `{t : I × I × I // t.1 < t.2.1 ∧ t.2.1 < t.2.2}` with
`Set.powersetCard I 3`, so sums and products over increasing pairs or triples can be compared with
sums over two- or three-element sets. For instance, a finite linear order with `n` elements has
`n.choose 3` increasing triples.

For `k + p = N`, the indices `k, …, N - 1` of `Fin N` form the `p`-subset `TauCeti.topBlock h`,
built through `Set.powersetCard.ofFinEmbEquiv` from the order embedding `a ↦ k + a`. Its increasing
enumeration is `a ↦ k + a`, an index lies in it exactly when it is at least `k`, and every other
`p`-subset meets the first `k` indices; its complement is the initial `k`-subset
`0, …, k - 1` (`TauCeti.ofFinEmbEquiv_castLE_eq_compl_topBlock`). Transported along a bijection
`σ : Fin N ≃ ι`, it is the only `p`-subset of `ι` whose elements `t` all satisfy `k ≤ σ⁻¹ t`.

The shuffle of two disjoint fixed-cardinality subsets lists the increasing enumeration of the first
followed by that of the second. Mapping along an order embedding (or order isomorphism) commutes
with increasing enumerations and preserves shuffle permutations, while an order isomorphism also
preserves shuffle signs. The shuffle of a singleton `{i}` with `s.erase i` lists `i` first and then
`s.erase i`, and in the presentation `Fin (n + 1)` it is the inverse cycle moving the position of
`i` in `s` to the front. For an `r`-subset `T` of `Fin m`, the shuffle sorting `T` followed by its
complement `Tᶜ` has sign `(-1) ^ (∑ i ∈ T, i - r * (r - 1) / 2)`, so the product of the shuffle
signs of two `r`-subsets `S` and `T` is `(-1) ^ (∑ i ∈ S, i + ∑ j ∈ T, j)`.
-/

public section

open Finset

namespace Set.powersetCard

variable {I : Type*} [LinearOrder I]

/-- The shuffle of two disjoint fixed-cardinality subsets `u` and `t` lists the increasing
enumeration of `u`, followed by the increasing enumeration of `t`, inside the increasing
enumeration of their union. -/
theorem orderEmbOfFin_permOfDisjoint {m n : ℕ} (u : powersetCard I m) (t : powersetCard I n)
    (hdisj : Disjoint u.val t.val) (j : Fin (m + n)) :
    (Set.powersetCard.disjUnion hdisj).val.orderEmbOfFin (Set.powersetCard.disjUnion hdisj).prop
      (Set.powersetCard.permOfDisjoint hdisj j) =
    Sum.elim (u.val.orderEmbOfFin u.prop) (t.val.orderEmbOfFin t.prop) (finSumFinEquiv.symm j) := by
  have hx : (Set.powersetCard.disjUnion hdisj).val.orderEmbOfFin
      (Set.powersetCard.disjUnion hdisj).prop (Set.powersetCard.permOfDisjoint hdisj j) =
      Equiv.Finset.disjUnionEquiv u.val t.val hdisj
        (((Set.powersetCard.orderIsoOfFin u).sumCongr
          (Set.powersetCard.orderIsoOfFin t)) (finSumFinEquiv.symm j)) :=
    congrArg Subtype.val ((Set.powersetCard.orderIsoOfFin
      (Set.powersetCard.disjUnion hdisj)).apply_symm_apply _)
  rw [hx]
  generalize finSumFinEquiv.symm j = z
  rcases z with a | b
  · rw [Sum.elim_inl]
    exact (congrArg Subtype.val (Equiv.Finset.disjUnionEquiv_inl _ _)).trans rfl
  · rw [Sum.elim_inr]
    exact (congrArg Subtype.val (Equiv.Finset.disjUnionEquiv_inr _ _)).trans rfl

/-- The shuffle of the singleton `{i}` and `s.erase i` places `i` first, followed by the
increasing enumeration of `s.erase i`. -/
theorem orderEmbOfFin_permOfDisjoint_singleton_erase (i : I) (s : Finset I) {n : ℕ}
    (hn : (s.erase i).card = n)
    (hdisj : Disjoint (⟨{i}, Finset.card_singleton i⟩ : Set.powersetCard I 1).val
      (⟨s.erase i, hn⟩ : Set.powersetCard I n).val) (j : Fin (n + 1)) :
    (Set.powersetCard.disjUnion hdisj).val.orderEmbOfFin (Set.powersetCard.disjUnion hdisj).prop
      (Set.powersetCard.permOfDisjoint hdisj ((finCongr (Nat.add_comm 1 n)).symm j)) =
    (Fin.cons i ((s.erase i).orderEmbOfFin hn) : Fin (n + 1) → I) j := by
  rw [orderEmbOfFin_permOfDisjoint]
  cases j using Fin.cases with
  | zero =>
      have hzero : finSumFinEquiv.symm ((finCongr (Nat.add_comm 1 n)).symm 0) =
          Sum.inl (0 : Fin 1) := by
        apply finSumFinEquiv.injective
        apply Fin.ext
        rfl
      rw [hzero, Fin.cons_zero, Sum.elim_inl]
      -- The unique increasing enumeration of a singleton is constant at its element.
      exact Finset.orderEmbOfFin_singleton i 0
  | succ q =>
      have hsucc : finSumFinEquiv.symm ((finCongr (Nat.add_comm 1 n)).symm q.succ) =
          Sum.inr q := by
        apply finSumFinEquiv.injective
        rw [finSumFinEquiv.apply_symm_apply]
        apply Fin.ext
        simp
        omega
      rw [hsucc, Fin.cons_succ, Sum.elim_inr]

/-- The shuffle of the singleton `{i}` and `s.erase i`, in the presentation `Fin (n + 1)`, is the
inverse cycle moving the position of `i` in the increasing enumeration of `s` to the front. -/
theorem conj_permOfDisjoint_singleton_erase (i : I) (s : Finset I) (hi : i ∈ s) {n : ℕ}
    (hn : (s.erase i).card = n) (hsCard : s.card = n + 1)
    (hdisj : Disjoint (⟨{i}, Finset.card_singleton i⟩ : Set.powersetCard I 1).val
      (⟨s.erase i, hn⟩ : Set.powersetCard I n).val) :
    (finCongr (Nat.add_comm 1 n)).symm.trans
      ((Set.powersetCard.permOfDisjoint hdisj).trans (finCongr (Nat.add_comm 1 n))) =
    ((s.orderIsoOfFin hsCard).symm ⟨i, hi⟩).cycleRange.symm := by
  classical
  let e : Fin (n + 1) ↪o I := s.orderEmbOfFin hsCard
  let k : Fin (n + 1) := (s.orderIsoOfFin hsCard).symm ⟨i, hi⟩
  have hek : e k = i :=
    congrArg Subtype.val ((s.orderIsoOfFin hsCard).apply_symm_apply ⟨i, hi⟩)
  have hremove : k.removeNth (fun j ↦ e j) = (s.erase i).orderEmbOfFin hn :=
    Finset.removeNth_orderEmbOfFin_symm_eq i s hi hsCard hn
  have hdval : (Set.powersetCard.disjUnion hdisj).val = s := by
    simp [hi]
  let p : Equiv.Perm (Fin (1 + n)) := Set.powersetCard.permOfDisjoint hdisj
  let c : Fin (1 + n) ≃ Fin (n + 1) := finCongr (Nat.add_comm 1 n)
  have hec : ∀ q : Fin (1 + n), e (c q) =
      (Set.powersetCard.disjUnion hdisj).val.orderEmbOfFin
        (Set.powersetCard.disjUnion hdisj).prop q := by
    intro q
    have key : ∀ (V : Finset I) (_ : V = s) (pf : V.card = 1 + n),
        s.orderEmbOfFin hsCard (c q) = V.orderEmbOfFin pf q := by
      rintro V rfl pf
      exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp [c])
    exact key _ hdval _
  apply Equiv.ext
  intro j
  apply e.injective
  -- Unfold the conjugated shuffle so both sides are compared in the increasing enumeration.
  change e (c (p (c.symm j))) = e (k.cycleRange.symm j)
  have hrhs : e (k.cycleRange.symm j) =
      (Fin.cons (e k) (k.removeNth (fun q ↦ e q)) : Fin (n + 1) → I) j := by
    simpa only [Function.comp_apply] using
      congrFun (Fin.cons_removeNth_eq_comp_cycleRange_symm e k) j |>.symm
  rw [hrhs, hek]
  -- The disjoint-union permutation enumerates the singleton first and the erased set second.
  change e (c (p (c.symm j))) =
    (Fin.cons i (k.removeNth (fun q ↦ e q)) : Fin (n + 1) → I) j
  rw [hremove]
  rw [hec]
  exact orderEmbOfFin_permOfDisjoint_singleton_erase i s hn hdisj j

section Fin

variable {m r : ℕ}

end Fin

end Set.powersetCard

open Set.powersetCard

namespace TauCeti

variable {p N : ℕ}

end TauCeti
