module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible

/-!
# An obstruction to splitting a power on the punctured plane

Lift the two nonvanishing functions to logarithms on their whole
affine charts. After passage to the exponential cover, comparing
the two lifts over one period determines the exponent.
-/

public section

open Function Complex

namespace ComplexGeometry

theorem exists_continuous_log {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {f : X → ℂ} (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    ∃ g : C(X,ℂ), ∀ x, exp (g x) = f x := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let p : C(X,{z : ℂ // z ≠ 0}) := ⟨fun y ↦ ⟨_,hn y⟩,hf.subtype_mk _⟩
  obtain ⟨g,⟨_,he⟩,_⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts p x
    (log (f x)) (Subtype.ext (exp_log (hn x)))
  exact ⟨g,fun y ↦ congrArg Subtype.val (congrFun he y)⟩

theorem exponent_eq_zero_of_continuous_split {f g : ℂ → ℂ} {n : ℤ}
    (hf : Continuous f) (hg : Continuous g) (hf' : ∀ z, f z ≠ 0) (hg' : ∀ z, g z ≠ 0)
    (he : ∀ z : ℂ, z ≠ 0 → g z⁻¹ = (z⁻¹) ^ n * f z) : n = 0 := by
  obtain ⟨a,ha⟩ := exists_continuous_log hf hf'
  obtain ⟨b,hb⟩ := exists_continuous_log hg hg'
  let d (t : ℂ) := b (exp (-t)) - (n * (-t) + a (exp t))
  have hd (t : ℂ) : exp (d t) = 1 := by
    unfold d
    rw [exp_sub,hb,exp_add,exp_intCast_mul,ha,exp_neg,he _ (exp_ne_zero _)]
    exact div_self (mul_ne_zero (zpow_ne_zero _ (inv_ne_zero (exp_ne_zero _))) (hf' _))
  have hc : d = fun _ ↦ d 0 := by
    refine isCoveringMap_exp.eq_of_comp_eq (by unfold d; fun_prop) continuous_const ?_ 0 rfl
    exact funext fun t ↦ Subtype.ext ((hd t).trans (hd 0).symm)
  have h := congrFun hc (2 * Real.pi * I)
  simp only [d,exp_neg,exp_two_pi_mul_I,exp_zero,inv_one,neg_zero,mul_zero,zero_add,
    sub_right_inj,add_eq_right] at h
  have : (n : ℂ) = 0 := (mul_eq_zero.mp h).resolve_right (by
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hp) I_ne_zero))
  exact_mod_cast this

end ComplexGeometry
