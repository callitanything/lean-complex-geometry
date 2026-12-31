module

public import ComplexGeometry.LineBundle.Section.Power.PairMultiplierCover
public import Mathlib.Algebra.Polynomial.Roots

/-! # The common exponent of two multipliers -/

@[expose] public noncomputable section

open Set Polynomial

namespace ComplexGeometry

/-- A positive power equation has finitely many complex solutions. -/
theorem finite_complex_power_fibre {m : ℕ} (hm : 0 < m) (c : ℂ) :
    {z : ℂ | z ^ m = c}.Finite := by
  have h := Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero hm c)
  convert h using 1
  ext z
  simp [Polynomial.IsRoot, sub_eq_zero]

/-- Only finitely many pairs have any prescribed positive powers. -/
theorem finite_unit_pair_power_fibre {m : ℕ} (hm : 0 < m) (a b : ℂˣ) :
    {g : ℂˣ × ℂˣ | g.1 ^ m = a ∧ g.2 ^ m = b}.Finite := by
  let S : Set ℂˣ := {z | z ^ m = a}
  let T : Set ℂˣ := {z | z ^ m = b}
  have hS : S.Finite := by
    refine ((finite_complex_power_fibre hm (a : ℂ)).preimage Units.val_injective.injOn).subset ?_
    intro x hx
    simpa using congrArg (fun u : ℂˣ ↦ (u : ℂ)) hx
  have hT : T.Finite := by
    refine ((finite_complex_power_fibre hm (b : ℂ)).preimage Units.val_injective.injOn).subset ?_
    intro x hx
    simpa using congrArg (fun u : ℂˣ ↦ (u : ℂ)) hx
  exact hS.prod hT

/-- A chosen exponent shared by both multipliers. -/
noncomputable def commonMultiplierDegree (a b : ℂˣ) (m : ℕ)
    (g : commonPowerMultipliers a b m) : ℤ := Classical.choose g.property

theorem commonMultiplierDegree_spec (a b : ℂˣ) (m : ℕ)
    (g : commonPowerMultipliers a b m) :
    g.val.1 ^ m = a ^ ((m : ℤ) * commonMultiplierDegree a b m g) ∧
    g.val.2 ^ m = b ^ ((m : ℤ) * commonMultiplierDegree a b m g) :=
  Classical.choose_spec g.property

/-- Every multiplier with a fixed exponent lies in a finite set. -/
theorem finite_commonMultiplierDegree_fibre (a b : ℂˣ) {m : ℕ} (hm : 0 < m) (n : ℤ) :
    {g : commonPowerMultipliers a b m | commonMultiplierDegree a b m g = n}.Finite := by
  refine ((finite_unit_pair_power_fibre hm (a ^ ((m : ℤ) * n))
    (b ^ ((m : ℤ) * n))).preimage Subtype.val_injective.injOn).subset ?_
  intro g hg
  change commonMultiplierDegree a b m g = n at hg
  have h := commonMultiplierDegree_spec a b m g
  rw [hg] at h
  exact h

/-- A power relation between nonzero complex numbers determines their norms. -/
theorem norm_unit_of_power_eq (u a : ℂˣ) {m : ℕ} (hm : 0 < m) (n : ℤ)
    (h : u ^ m = a ^ ((m : ℤ) * n)) : ‖(u : ℂ)‖ = ‖(a : ℂ)‖ ^ n := by
  have hp := congrArg (fun v : ℂˣ ↦ ‖(v : ℂ)‖) h
  simp only [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, norm_pow, norm_zpow] at hp
  have he : ‖(a : ℂ)‖ ^ ((m : ℤ) * n) = (‖(a : ℂ)‖ ^ n) ^ m := by
    rw [mul_comm, zpow_mul, zpow_natCast]
  rw [he] at hp
  exact (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _) hm.ne').mp hp

/-- The norm of the first multiplier is the chosen integral power. -/
theorem commonMultiplierDegree_norm (a b : ℂˣ) {m : ℕ} (hm : 0 < m)
    (g : commonPowerMultipliers a b m) :
    ‖(g.val.1 : ℂ)‖ = ‖(a : ℂ)‖ ^ commonMultiplierDegree a b m g :=
  norm_unit_of_power_eq g.val.1 a hm _ (commonMultiplierDegree_spec a b m g).1

/-- The norm of the second multiplier is the same integral power. -/
theorem commonMultiplierDegree_norm_snd (a b : ℂˣ) {m : ℕ} (hm : 0 < m)
    (g : commonPowerMultipliers a b m) :
    ‖(g.val.2 : ℂ)‖ = ‖(b : ℂ)‖ ^ commonMultiplierDegree a b m g :=
  norm_unit_of_power_eq g.val.2 b hm _ (commonMultiplierDegree_spec a b m g).2

/-- A norm different from one makes the common exponent additive. -/
theorem commonMultiplierDegree_mul (a b : ℂˣ) {m : ℕ} (hm : 0 < m)
    (ha : ‖(a : ℂ)‖ ≠ 1) (g h : commonPowerMultipliers a b m) :
    commonMultiplierDegree a b m (g * h) =
      commonMultiplierDegree a b m g + commonMultiplierDegree a b m h := by
  apply (zpow_right_injective₀ (norm_pos_iff.mpr (Units.ne_zero a)) ha)
  calc
    ‖(a : ℂ)‖ ^ commonMultiplierDegree a b m (g * h) = ‖((g * h).val.1 : ℂ)‖ :=
      (commonMultiplierDegree_norm a b hm (g * h)).symm
    _ = ‖(g.val.1 : ℂ)‖ * ‖(h.val.1 : ℂ)‖ := by simp
    _ = ‖(a : ℂ)‖ ^ commonMultiplierDegree a b m g *
        ‖(a : ℂ)‖ ^ commonMultiplierDegree a b m h := by
      rw [commonMultiplierDegree_norm a b hm g, commonMultiplierDegree_norm a b hm h]
    _ = ‖(a : ℂ)‖ ^ (commonMultiplierDegree a b m g + commonMultiplierDegree a b m h) := by
      rw [zpow_add₀ (norm_ne_zero_iff.mpr (Units.ne_zero a))]


end ComplexGeometry
