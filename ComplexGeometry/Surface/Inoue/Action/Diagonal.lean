module

public import ComplexGeometry.Surface.Inoue.Basic
import ComplexGeometry.Surface.Inoue.Upper.Betti
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Constraints on the two diagonal entries of Inoue transformations
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

open UpperAffine

theorem UpperExtension.group_le_volume (d : UpperExtension) {k : ℕ}
    (h : d.step ∈ volumeGroup k) : d.group ≤ volumeGroup k := by
  apply sup_le _ (Subgroup.zpowers_le.mpr h)
  intro g hg
  obtain ⟨ha, hr⟩ := d.diagonal_eq hg
  change ‖det g‖ ^ 2 = g.a ^ k
  simp [det, ha, hr]

namespace IsInoueGroup

variable {H : Subgroup UpperAffine} (h : IsInoueGroup H)
include h

theorem expanding : Expanding H := by
  obtain ⟨d, rfl, _⟩ := h.exists_extension
  exact d.expanding

theorem rank_one {X : Type*} [TopologicalSpace X] {p : InouePlane → X}
    (hp : IsQuotientCoveringMap p H) :
    Cardinal.toENat (Module.rank ℝ (RealCharacters H)) = 1 := by
  obtain ⟨d, rfl, hr⟩ := h.exists_extension
  have := hp.surjective.pathConnectedSpace hp.continuous
  obtain ⟨e⟩ := InouePlane.fundamentalGroup hp (p InouePlane.base)
  exact (firstBettiNumber_eq_of_fundamentalGroup _ e).symm.trans
    (d.firstBettiNumber_eq_one hp hr)

theorem r_eq_one (g : H) (ha : g.val.a = 1) : g.val.r = 1 := by
  obtain ⟨d, rfl, _⟩ := h.exists_extension
  exact (d.diagonal_eq ((d.mem_level_iff g).mpr ha)).2

theorem volume_le_two : ∃ k : ℕ, k ≤ 2 ∧ H ≤ volumeGroup k := by
  cases h with
  | translation d =>
    rw [← d.group_eq]
    exact ⟨1, by decide, d.data.extension.group_le_volume d.data.step_mem⟩
  | shear d =>
    rw [← d.group_eq]
    exact ⟨2, by decide, d.extension.group_le_volume d.step_mem⟩

theorem norm_r_le_one (g : H) (ha : 1 < g.val.a) : ‖g.val.r‖ ≤ 1 := by
  obtain ⟨k, hk, hv⟩ := h.volume_le_two
  have he : ‖(g.val.a : ℂ) * g.val.r‖ ^ 2 = g.val.a ^ k := hv g.property
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos g.val.pos, mul_pow] at he
  have hh := pow_le_pow_right₀ ha.le hk
  rw [← he] at hh
  have hh' : ‖g.val.r‖ ^ 2 ≤ 1 := (mul_le_mul_iff_right₀
    (pow_pos g.val.pos 2)).mp (by rw [mul_one]; exact hh)
  nlinarith

theorem r_ne_sq (g : H) (ha : 1 < g.val.a) : g.val.r ≠ (g.val.a : ℂ) ^ 2 := by
  intro he
  have hh := h.norm_r_le_one g ha
  rw [he, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos g.val.pos] at hh
  exact (one_lt_pow₀ ha (by decide : (2 : ℕ) ≠ 0)).not_ge hh

end IsInoueGroup

namespace UpperAffine

theorem norm_r_of_volume {k : ℕ} (g : UpperAffine) (hg : g ∈ volumeGroup k) :
    ‖g.r‖ ^ 2 = g.a ^ ((k : ℤ) - 2) := by
  change ‖(g.a : ℂ) * g.r‖ ^ 2 = g.a ^ k at hg
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos g.pos, mul_pow] at hg
  rw [zpow_sub₀ g.pos.ne', zpow_natCast, ← hg, zpow_ofNat, mul_comm, mul_div_cancel_right₀]
  exact (pow_pos g.pos _).ne'

end UpperAffine

end ComplexGeometry
