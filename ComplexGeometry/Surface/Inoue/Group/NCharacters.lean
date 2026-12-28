module

public import ComplexGeometry.Surface.Inoue.Group.Action
import Mathlib.Tactic.LinearCombination

/-!
# Real eigencharacters of horizontal shear periods
-/

public section

namespace ComplexGeometry

namespace ShearLattice

variable (d : ShearLattice)

theorem character (φ : (Fin 2 → ℤ) →+ ℝ) :
    ∃ u v : ℝ, ∀ l, φ l = u * d.base (cast l) + v * d.slope (cast l) := by
  let A := φ (axis 0 1)
  let B := φ (axis 1 1)
  let w := fun x y ↦ d.coords x y 0 * A + d.coords x y 1 * B
  refine ⟨w 1 0,w 0 1,fun l ↦ ?_⟩
  have hl : l = (l 0) • axis 0 1 + (l 1) • axis 1 1 := by
    funext i
    fin_cases i <;> simp [axis]
  calc
    φ l = (l 0 : ℝ) * A + (l 1 : ℝ) * B := by
      conv => lhs; rw [hl, map_add, map_zsmul, map_zsmul]
      simp [A, B]
    _ = w (d.base (cast l)) (d.slope (cast l)) := by simp only [w, d.coords_apply]; rfl
    _ = _ := by simp only [w, coords, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

theorem independent {u v : ℝ}
    (h : ∀ l, u * d.base (cast l) + v * d.slope (cast l) = 0) : u = 0 ∧ v = 0 := by
  have h₀ := h (axis 0 1)
  have h₁ := h (axis 1 1)
  simp [axis, base, slope, cast] at h₀ h₁
  constructor
  · apply (mul_eq_zero.mp (show (d.v 0 * d.u 1 - d.v 1 * d.u 0) * u = 0 by
      linear_combination d.v 0 * h₁ - d.v 1 * h₀)).resolve_left d.area_ne
  · apply (mul_eq_zero.mp (show (d.v 0 * d.u 1 - d.v 1 * d.u 0) * v = 0 by
      linear_combination d.u 1 * h₀ - d.u 0 * h₁)).resolve_left d.area_ne

end ShearLattice

namespace InoueNMatrix

variable (d : InoueNMatrix)

theorem expanding_eigencharacter (φ : (Fin 2 → ℤ) →+ ℝ) {c : ℝ} (hc : 1 < c)
    (h : ∀ l, φ (d.action l) = c * φ l) :
    ∃ u : ℝ, ∀ l, φ l = u * d.lattice.base (ShearLattice.cast l) := by
  obtain ⟨u,v,hφ⟩ := d.lattice.character φ
  have h₁ := d.lattice.independent (u := (d.a - c) * u) (v := (d.N.det / d.a - c) * v)
    (fun l ↦ by
      have e := h l
      rw [hφ, hφ, d.base_action, d.slope_action] at e
      linear_combination e)
  have hne : (d.N.det : ℝ) / d.a ≠ c := by
    intro he
    have hc' := d.norm_contracts
    rw [he, Real.norm_eq_abs, abs_of_pos (one_pos.trans hc)] at hc'
    exact hc.not_ge hc'.le
  have hv := (mul_eq_zero.mp h₁.2).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨u,fun l ↦ by rw [hφ, hv, zero_mul, add_zero]⟩

end InoueNMatrix

end ComplexGeometry
