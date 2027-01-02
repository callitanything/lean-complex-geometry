module

import ComplexGeometry.Analysis.HalfPlane.HalfPlanePeriod
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Affine functions from a real period and a dilation modulo linear terms
-/

public section

namespace ComplexGeometry

private theorem derivative_laws {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z)
    {a b : ℝ} {c d e u v : ℂ}
    (hs : ∀ z : ℂ, 0 < z.im → f (a * z) = c * f z + d * z + e)
    (ht : ∀ z : ℂ, 0 < z.im → f (z + b) = f z + u * z + v) :
    (∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ (deriv f) z) ∧
    (∀ z : ℂ, 0 < z.im → (a : ℂ) * deriv f (a * z) = c * deriv f z + d) ∧
    (∀ z : ℂ, 0 < z.im → deriv f (z + b) = deriv f z + u) := by
  let D : Set ℂ := {z | 0 < z.im}
  have hDo : IsOpen D := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ f D := fun z hz => (hf z hz).differentiableWithinAt
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact ((hd.deriv hDo) z hz).differentiableAt (hDo.mem_nhds hz)
  · intro z hz
    have heq : (fun w : ℂ => f (a * w)) =ᶠ[nhds z] (fun w => c * f w + d * w + e) := by
      filter_upwards [hDo.mem_nhds hz] with w hw
      exact hs w hw
    have hh := heq.deriv_eq
    rw [deriv_comp_mul_left] at hh
    simp only [smul_eq_mul] at hh
    have h1 : DifferentiableAt ℂ (fun w : ℂ => c * f w) z := (hf z hz).const_mul c
    have h2 : DifferentiableAt ℂ (fun w : ℂ => d * w) z := by fun_prop
    rw [deriv_add_const] at hh
    change (a : ℂ) * deriv f (a * z) = deriv ((fun w => c * f w) + (fun w => d * w)) z at hh
    rw [deriv_add h1 h2, deriv_const_mul_field, deriv_const_mul_id] at hh
    simpa using hh
  · intro z hz
    have heq : (fun w : ℂ => f (w + b)) =ᶠ[nhds z] (fun w => f w + u * w + v) := by
      filter_upwards [hDo.mem_nhds hz] with w hw
      exact ht w hw
    have hh := heq.deriv_eq
    rw [deriv_comp_add_const] at hh
    have h2 : DifferentiableAt ℂ (fun w : ℂ => u * w) z := by fun_prop
    rw [deriv_add_const] at hh
    change deriv f (z + b) = deriv (f + (fun w => u * w)) z at hh
    rw [deriv_add (hf z hz) h2, deriv_const_mul_id] at hh
    simpa using hh

theorem const_of_dilation_translation {f : ℂ → ℂ}
    (hf : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ f w)
    {a b : ℝ} {c : ℂ} (ha : 1 < a) (hb : b ≠ 0) (hc : c ≠ 0)
    (hs : ∀ w : ℂ, 0 < w.im → f (a * w) = c * f w)
    (ht : ∀ w : ℂ, 0 < w.im → f (w + b) = f w) :
    ∀ w : ℂ, 0 < w.im → f w = f Complex.I := by
  by_cases hc1 : c = 1
  · have ha0 : 0 < a := by linarith
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ha0)
    have hscale : ∀ z : ℂ, 0 < z.im → f (a * z) = c * f z + 0 * z + 0 := by simpa using hs
    have hshift : ∀ z : ℂ, 0 < z.im → f (z + b) = f z + 0 * z + 0 := by simpa using ht
    obtain ⟨hder, hds, hdt⟩ := derivative_laws hf hscale hshift
    have hratio : c / (a : ℂ) ≠ 1 := by
      rw [hc1]
      intro h
      have : (1 : ℂ) = a := (div_eq_one_iff_eq haC).mp h
      have : (1 : ℝ) = a := Complex.ofReal_injective (by simpa using this)
      linarith
    have hzero : ∀ z : ℂ, 0 < z.im → deriv f z = 0 := by
      apply eq_zero_of_dilation_period hder ha hb (div_ne_zero hc haC) hratio
      · intro z hz
        have hh := hds z hz
        simp only [add_zero] at hh
        rw [div_mul_eq_mul_div]
        exact (eq_div_iff haC).2 (by simpa [mul_comm] using hh)
      · intro z hz
        simpa using hdt z hz
    let D : Set ℂ := {z | 0 < z.im}
    have hDo : IsOpen D := isOpen_lt continuous_const Complex.continuous_im
    have hDc : IsPreconnected D := (convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm |>.isPreconnected
    have hd : DifferentiableOn ℂ f D := fun z hz => (hf z hz).differentiableWithinAt
    intro z hz
    exact hDo.is_const_of_deriv_eq_zero hDc hd (fun x hx => hzero x hx) hz (by simp [D])
  · have hz := eq_zero_of_dilation_period hf ha hb hc hc1 hs ht
    intro z hz'
    rw [hz z hz', hz Complex.I (by simp)]

theorem affine_of_dilation_translation {f : ℂ → ℂ}
    (hf : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ f w)
    {a b : ℝ} {c d e u v : ℂ} (ha : 1 < a) (hb : b ≠ 0) (hc : c ≠ 0)
    (hc' : c ≠ (a : ℂ) ^ 2)
    (hs : ∀ w : ℂ, 0 < w.im → f (a * w) = c * f w + d * w + e)
    (ht : ∀ w : ℂ, 0 < w.im → f (w + b) = f w + u * w + v) :
    ∃ s t : ℂ, ∀ w : ℂ, 0 < w.im → f w = s * w + t := by
  have ha0 : 0 < a := by linarith
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ha0)
  obtain ⟨hder, hds, hdt⟩ := derivative_laws hf hs ht
  have hs1 : ∀ z : ℂ, 0 < z.im →
      deriv f (a * z) = (c / a) * deriv f z + 0 * z + d / a := by
    intro z hz
    have hh := hds z hz
    simp only [zero_mul, add_zero]
    field_simp
    linear_combination hh
  have ht1 : ∀ z : ℂ, 0 < z.im →
      deriv f (z + b) = deriv f z + 0 * z + u := by
    intro z hz
    simpa using hdt z hz
  obtain ⟨hder2, hds2, hdt2⟩ := derivative_laws hder hs1 ht1
  have hratio : c / (a : ℂ)^2 ≠ 1 := by
    intro hh
    exact hc' ((div_eq_one_iff_eq (pow_ne_zero 2 haC)).mp hh)
  have hzero : ∀ z : ℂ, 0 < z.im → deriv (deriv f) z = 0 := by
    apply eq_zero_of_dilation_period hder2 ha hb (div_ne_zero hc (pow_ne_zero 2 haC)) hratio
    · intro z hz
      have hh := hds2 z hz
      simp only [add_zero] at hh
      field_simp
      field_simp at hh
      linear_combination hh
    · intro z hz
      simpa using hdt2 z hz
  let D : Set ℂ := {z | 0 < z.im}
  have hDo : IsOpen D := isOpen_lt continuous_const Complex.continuous_im
  have hDc : IsPreconnected D := (convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm |>.isPreconnected
  have hgd : DifferentiableOn ℂ (deriv f) D := fun z hz => (hder z hz).differentiableWithinAt
  have hconst : ∀ z : ℂ, 0 < z.im → deriv f z = deriv f Complex.I := by
    intro z hz
    exact hDo.is_const_of_deriv_eq_zero hDc hgd (fun x hx => hzero x hx) hz (by simp [D])
  let s : ℂ := deriv f Complex.I
  let g : ℂ → ℂ := fun z => f z - s * z
  have hgd' : DifferentiableOn ℂ g D := by
    intro z hz
    have hl : DifferentiableAt ℂ (fun z : ℂ => s * z) z := by fun_prop
    exact ((hf z hz).sub hl).differentiableWithinAt
  have hz' : ∀ z : ℂ, 0 < z.im → deriv g z = 0 := by
    intro z hz
    dsimp [g]
    have hl : DifferentiableAt ℂ (fun z : ℂ => s * z) z := by fun_prop
    change deriv (f - (fun z : ℂ => s * z)) z = 0
    rw [deriv_sub (hf z hz) hl, deriv_const_mul_id, hconst z hz]
    exact sub_self _
  have hgconst : ∀ z : ℂ, 0 < z.im → g z = g Complex.I := by
    intro z hz
    exact hDo.is_const_of_deriv_eq_zero hDc hgd' (fun x hx => hz' x hx) hz (by simp [D])
  refine ⟨s, g Complex.I, ?_⟩
  intro z hz
  have hh := hgconst z hz
  dsimp [g] at hh
  linear_combination hh

end ComplexGeometry
