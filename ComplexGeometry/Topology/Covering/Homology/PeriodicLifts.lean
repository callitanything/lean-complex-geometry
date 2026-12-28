module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Abel

/-!
# Periods of lifts to a finite covering

A period downstairs has a positive multiple that is a period of a given
lift, with multiplier at most the number of sheets. A factorial works
simultaneously for every period, even for a nonnormal covering.
-/

public section

open Function Set

namespace ComplexGeometry

variable {E X Y : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PreconnectedSpace E] [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y} {f : E → X}
  {v : E} {d : ℕ}

theorem exists_periodic_lift (hπ : IsCoveringMap π)
    (hc : Nat.card {x : X // π x = π (f 0)} = d) (hd : 0 < d)
    (hf : Continuous f) (hp : Periodic (π ∘ f) v) :
    ∃ k : ℕ, 0 < k ∧ k ≤ d ∧ Periodic f (k • v) := by
  classical
  let F := {x : X // π x = π (f 0)}
  have : Finite F := Nat.finite_of_card_ne_zero (hc ▸ hd.ne')
  let : Fintype F := Fintype.ofFinite F
  let b : Fin (d + 1) → F := fun i ↦ ⟨f (i.val • v), by
    simpa only [comp_apply, zero_add] using hp.nsmul i.val 0⟩
  have hl : Fintype.card F < Fintype.card (Fin (d + 1)) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hc ▸ Nat.lt_succ_self d
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt b hl
  wlog h : i < j generalizing i j
  · exact this j i hij.symm he.symm (lt_of_le_of_ne (le_of_not_gt h) hij.symm)
  have hproj (i : Fin (d + 1)) : π ∘ (fun z ↦ f (z + i.val • v)) = π ∘ f :=
    funext (hp.nsmul i.val)
  have heq := hπ.eq_of_comp_eq
    (hf.comp (continuous_id.add (continuous_const (y := j.val • v))))
    (hf.comp (continuous_id.add (continuous_const (y := i.val • v))))
    ((hproj j).trans (hproj i).symm) 0 (by
      simpa only [comp_apply, Pi.add_apply, id_eq, zero_add] using
        (show f (j.val • v) = f (i.val • v) from congrArg Subtype.val he.symm))
  refine ⟨j.val - i.val, by omega, by omega, fun z ↦ ?_⟩
  have hv := congrFun heq (z - i.val • v)
  simp only [comp_apply, Pi.add_apply, id_eq, sub_add_cancel] at hv
  have hdif : (j.val - i.val) • v = j.val • v - i.val • v := by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel (Nat.le_of_lt h)]
  rw [← hv, hdif]
  congr 1
  abel

theorem periodic_lift_factorial (hπ : IsCoveringMap π)
    (hc : Nat.card {x : X // π x = π (f 0)} = d) (hd : 0 < d)
    (hf : Continuous f) (hp : Periodic (π ∘ f) v) :
    Periodic f (d.factorial • v) := by
  obtain ⟨k, hk, hkd, hp'⟩ := exists_periodic_lift hπ hc hd hf hp
  obtain ⟨m, h⟩ := Nat.dvd_factorial hk hkd
  rw [h, mul_comm, mul_smul]
  exact hp'.nsmul m

end ComplexGeometry
