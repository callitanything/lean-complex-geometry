module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Cyclic actions from iterates

If every point has the same least positive period, the action by iteration
of the cyclic group of that order is free.
-/

@[expose] public section

open Function

namespace ComplexGeometry

variable {X : Type*} {n : ℕ} [NeZero n] {f : X → X}

/-- The cyclic group acts by iterating a map of period dividing its order. -/
@[instance_reducible] def cyclicIterationAction (h : ∀ x, IsPeriodicPt f n x) :
    MulAction (Multiplicative (ZMod n)) X where
  smul g x := f^[g.toAdd.val] x
  one_smul x := by
    change f^[(0 : ZMod n).val] x = x
    rw [ZMod.val_zero, iterate_zero_apply]
  mul_smul a b x := by
    change f^[(a.toAdd + b.toAdd).val] x = f^[a.toAdd.val] (f^[b.toAdd.val] x)
    rw [ZMod.val_add, (h x).iterate_mod_apply, iterate_add_apply]

theorem cyclicIteration_smul_natCast (h : ∀ x, IsPeriodicPt f n x) (k : ℕ) (x : X) :
    let _ := cyclicIterationAction h
    Multiplicative.ofAdd (k : ZMod n) • x = f^[k] x := by
  change f^[(k : ZMod n).val] x = f^[k] x
  rw [ZMod.val_natCast, (h x).iterate_mod_apply]

theorem cyclicIteration_smul_one (h : ∀ x, IsPeriodicPt f n x) :
    let _ := cyclicIterationAction h
    (fun x : X ↦ Multiplicative.ofAdd (1 : ZMod n) • x) = f := by
  let _ := cyclicIterationAction h
  funext x
  simpa only [Nat.cast_one, iterate_one] using cyclicIteration_smul_natCast h 1 x

theorem cyclicIteration_free (h : ∀ x, IsPeriodicPt f n x)
    (hfree : ∀ (k : ℕ) (x : X), f^[k] x = x → n ∣ k) :
    let _ := cyclicIterationAction h
    IsCancelSMul (Multiplicative (ZMod n)) X := by
  let _ := cyclicIterationAction h
  constructor
  intro a b x he
  have hfix : (b⁻¹ * a) • x = x := by rw [mul_smul, he, inv_smul_smul]
  have hv := hfree (b⁻¹ * a).toAdd.val x hfix
  have hh : (b⁻¹ * a).toAdd.val = 0 := Nat.eq_zero_of_dvd_of_lt hv (ZMod.val_lt _)
  have hg : b⁻¹ * a = 1 := by
    apply Multiplicative.toAdd.injective
    rw [← ZMod.natCast_zmod_val (b⁻¹ * a).toAdd, hh, Nat.cast_zero]
    rfl
  exact (inv_mul_eq_one.mp hg).symm

theorem exists_power_of_zmod_generator (a : Multiplicative (ZMod n)) :
    ∃ k : ℤ, Multiplicative.ofAdd (1 : ZMod n) ^ k = a := by
  refine ⟨a.toAdd.val, ?_⟩
  rw [zpow_natCast]
  apply Multiplicative.toAdd.injective
  simp

end ComplexGeometry
