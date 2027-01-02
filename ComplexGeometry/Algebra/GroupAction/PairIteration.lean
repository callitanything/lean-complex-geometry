module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Free actions of a product of two cyclic groups
-/

public section

open Function

namespace ComplexGeometry

theorem exists_pair_iteration_action {X : Type*} {n m : ℕ} [NeZero n] [NeZero m]
    (f g : X → X) (hfg : Function.Commute f g)
    (hfree : ∀ (k l : ℕ) (x : X), f^[k] (g^[l] x) = x ↔ n ∣ k ∧ m ∣ l) :
    ∃ _ : MulAction (Multiplicative (ZMod n × ZMod m)) X,
      IsCancelSMul (Multiplicative (ZMod n × ZMod m)) X ∧
      ∀ (k l : ℕ) (x : X),
        Multiplicative.ofAdd ((k : ZMod n), (l : ZMod m)) • x = f^[k] (g^[l] x) := by
  have hf (x : X) : IsPeriodicPt f n x := by
    have h := (hfree n 0 x).mpr ⟨dvd_rfl, dvd_zero m⟩
    change f^[n] x = x
    simpa using h
  have hg (x : X) : IsPeriodicPt g m x := by
    have h := (hfree 0 m x).mpr ⟨dvd_zero n, dvd_rfl⟩
    change g^[m] x = x
    simpa using h
  let A : MulAction (Multiplicative (ZMod n × ZMod m)) X := {
    smul a x := f^[a.toAdd.1.val] (g^[a.toAdd.2.val] x)
    one_smul x := by
      change f^[(0 : ZMod n).val] (g^[(0 : ZMod m).val] x) = x
      simp
    mul_smul a b x := by
      change f^[(a.toAdd.1 + b.toAdd.1).val] (g^[(a.toAdd.2 + b.toAdd.2).val] x) =
        f^[a.toAdd.1.val] (g^[a.toAdd.2.val] (f^[b.toAdd.1.val] (g^[b.toAdd.2.val] x)))
      rw [ZMod.val_add, ZMod.val_add, (hg x).iterate_mod_apply,
        (hf _).iterate_mod_apply, iterate_add_apply, iterate_add_apply]
      rw [(hfg.iterate_iterate b.toAdd.1.val a.toAdd.2.val).eq] }
  let _ := A
  have hnat (k l : ℕ) (x : X) :
      Multiplicative.ofAdd ((k : ZMod n), (l : ZMod m)) • x = f^[k] (g^[l] x) := by
    change f^[(k : ZMod n).val] (g^[(l : ZMod m).val] x) = _
    rw [ZMod.val_natCast, ZMod.val_natCast, (hg x).iterate_mod_apply,
      (hf _).iterate_mod_apply]
  refine ⟨A, ?_, hnat⟩
  constructor
  intro a b x he
  have hfix : (b⁻¹ * a) • x = x := by rw [mul_smul, he, inv_smul_smul]
  let c := b⁻¹ * a
  have hv : n ∣ c.toAdd.1.val ∧ m ∣ c.toAdd.2.val := by
    apply (hfree _ _ x).mp
    exact hfix
  have h1 : c.toAdd.1.val = 0 := Nat.eq_zero_of_dvd_of_lt hv.1 (ZMod.val_lt _)
  have h2 : c.toAdd.2.val = 0 := Nat.eq_zero_of_dvd_of_lt hv.2 (ZMod.val_lt _)
  have hcz : c = 1 := by
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · change c.toAdd.1 = 0
      rw [← ZMod.natCast_zmod_val c.toAdd.1, h1, Nat.cast_zero]
    · change c.toAdd.2 = 0
      rw [← ZMod.natCast_zmod_val c.toAdd.2, h2, Nat.cast_zero]
  exact (inv_mul_eq_one.mp hcz).symm

end ComplexGeometry
