module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible

/-!
# The exponential cover of the punctured unit disc
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.UpperDisc

def upper : TopologicalSpace.Opens ℂ :=
  ⟨{z | 0 < z.im}, isOpen_lt continuous_const Complex.continuous_im⟩

def disc : TopologicalSpace.Opens ℂ :=
  ⟨{z | z ≠ 0 ∧ ‖z‖ < 1}, (isOpen_ne_fun continuous_id continuous_const).inter
    (isOpen_lt continuous_norm continuous_const)⟩

def q (z : ℂ) : ℂ := Complex.exp (z * (2 * Real.pi * Complex.I))

theorem q_mem_iff (z : ℂ) : q z ∈ disc ↔ z ∈ upper := by
  change Complex.exp (z * (2 * Real.pi * Complex.I)) ≠ 0 ∧
      ‖Complex.exp (z * (2 * Real.pi * Complex.I))‖ < 1 ↔ 0 < z.im
  simp [Complex.norm_exp, Real.exp_lt_one_iff, Complex.mul_re, Complex.mul_im]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

def proj (z : upper) : disc := ⟨q z.val, (q_mem_iff _).mpr z.property⟩

theorem covering : IsCoveringMap proj := by
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  let E : upper ≃ₜ (Complex.exp ⁻¹' (disc : Set ℂ)) :=
    (Homeomorph.mulRight₀ c hc).subtype (fun z => by
      change z ∈ upper ↔ q z ∈ disc
      exact (q_mem_iff z).symm)
  have hcover : IsCoveringMap (fun z : (Complex.exp ⁻¹' (disc : Set ℂ)) =>
      (⟨Complex.exp z.val, z.property⟩ : disc)) :=
    (Complex.isCoveringMapOn_exp.mono (by
      intro z hz
      exact hz.1)).isCoveringMap_restrictPreimage
  convert hcover.comp_homeomorph E using 1
  funext z
  apply Subtype.ext
  rfl

theorem onto : Surjective proj := by
  intro w
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc : c ≠ 0 := by dsimp [c]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  let z : ℂ := Complex.log w.val / c
  have hz : q z = w.val := by
    change Complex.exp (Complex.log w.val / c * c) = w.val
    rw [div_mul_cancel₀ _ hc, Complex.exp_log w.property.1]
  have hu : z ∈ upper := (q_mem_iff z).mp (hz ▸ w.property)
  exact ⟨⟨z, hu⟩, Subtype.ext hz⟩

theorem proj_eq_iff (x y : upper) : proj x = proj y ↔ ∃ n : ℤ, y.val = x.val + n := by
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [Subtype.ext_iff]
  change q x.val = q y.val ↔ _
  rw [q, q, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    apply mul_right_cancel₀ hc
    push_cast
    linear_combination -hn
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [hn]
    push_cast
    ring

theorem q_add_one (z : ℂ) : q (z + 1) = q z := by
  rw [q, q, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨1, ?_⟩
  push_cast
  ring

end ComplexGeometry.UpperDisc
