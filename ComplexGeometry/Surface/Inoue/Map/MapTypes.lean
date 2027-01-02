module

import ComplexGeometry.Surface.Inoue.Map.Multipliers
import ComplexGeometry.Surface.Inoue.Group.CubicPower
public import ComplexGeometry.Surface.Inoue.Group.Matrix
public import ComplexGeometry.Surface.Inoue.TypeN.Quotient

/-!
# Restrictions on maps between the three Inoue families
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

theorem InoueMatrix.exists_power_of_map (d e : InoueMatrix)
    {f : d.data.Surface → e.data.Surface}
    (hf : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ f) (hn : ¬ ∃ y, ∀ x, f x = y) :
    ∃ n : ℕ, 0 < n ∧ d.a = e.a ^ n ∧ d.b = e.b ^ n :=
  d.presentation.exists_power e.presentation hf hn

theorem InoueMatrix.constant_to_shear (d : InoueMatrix) (e : InoueNMatrix)
    {f : d.data.Surface → e.Surface}
    (hf : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ f) : ∃ y, ∀ x, f x = y := by
  by_contra hn
  obtain ⟨n, _, _, he⟩ := d.presentation.exists_power e.presentation hf hn
  change d.b = (e.N.det : ℂ) ^ n at he
  apply d.nonreal
  rw [he, ← Int.cast_pow, Complex.intCast_im]

namespace InoueNMatrix

theorem constant_to_translation (d : InoueNMatrix) (e : InoueMatrix)
    {f : d.Surface → e.data.Surface}
    (hf : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ f) : ∃ y, ∀ x, f x = y := by
  by_contra hn
  obtain ⟨n, hn', _, he⟩ := d.presentation.exists_power e.presentation hf hn
  change (d.N.det : ℂ) = e.b ^ n at he
  apply e.nonreal_pow hn'
  rw [← he]
  simp

variable (d e : InoueNMatrix)

theorem exists_power_of_map {f : d.Surface → e.Surface}
    (hf : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ f) (hn : ¬ ∃ y, ∀ x, f x = y) :
    ∃ n : ℕ, 0 < n ∧ d.a = e.a ^ n ∧ d.N.det = e.N.det ^ n := by
  obtain ⟨n, hn', ha, hr⟩ := d.presentation.exists_power e.presentation hf hn
  change (d.N.det : ℂ) = (e.N.det : ℂ) ^ n at hr
  exact ⟨n, hn', ha, by exact_mod_cast hr⟩

theorem det_eq_of_biholomorphic (f : d.Surface ≃ₘ⟮𝓘(ℂ, ℂ × ℂ), 𝓘(ℂ, ℂ × ℂ)⟯ e.Surface) :
    d.N.det = e.N.det := by
  have he : (d.N.det : ℂ) = e.N.det := (d.presentation.step_eq e.presentation f).2
  exact_mod_cast he

theorem constant_of_negative_positive (hd : d.N.det = -1) (he : e.N.det = 1)
    {f : d.Surface → e.Surface}
    (hf : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ f) : ∃ y, ∀ x, f x = y := by
  by_contra hn
  obtain ⟨n, _, _, hr⟩ := d.exists_power_of_map e hf hn
  norm_num [hd, he] at hr

theorem power_to_negative (he : e.N.det = -1) {f : d.Surface → e.Surface}
    (hf : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ f) (hn : ¬ ∃ y, ∀ x, f x = y) :
    ∃ n : ℕ, 0 < n ∧ d.a = e.a ^ n ∧ (Even n ↔ d.N.det = 1) ∧ (Odd n ↔ d.N.det = -1) := by
  obtain ⟨n, hn', ha, hr⟩ := d.exists_power_of_map e hf hn
  rw [he] at hr
  refine ⟨n, hn', ha, ?_⟩
  rw [hr, neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1),
    neg_one_pow_eq_neg_one_iff_odd (by decide : (-1 : ℤ) ≠ 1)]
  exact ⟨Iff.rfl, Iff.rfl⟩

end InoueNMatrix

end ComplexGeometry
