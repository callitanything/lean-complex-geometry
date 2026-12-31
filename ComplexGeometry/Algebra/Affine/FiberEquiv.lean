module

public import ComplexGeometry.Algebra.Affine.FiberMap

/-!
# Invertible triangular affine maps
-/

@[expose] public noncomputable section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry.AffineFiberMap

variable (A : AffineFiberMap)

def inverse : AffineFiberMap :=
  ⟨A.a⁻¹, -A.b / A.a, A.r⁻¹, -A.s / (A.a * A.r), (A.s * A.b / A.a - A.t) / A.r⟩

theorem inverse_left (ha : A.a ≠ 0) (hr : A.r ≠ 0) : LeftInverse A.inverse.apply A.apply := by
  intro x
  apply Prod.ext <;> simp only [inverse, apply] <;> field_simp <;> ring

theorem inverse_right (ha : A.a ≠ 0) (hr : A.r ≠ 0) : RightInverse A.inverse.apply A.apply := by
  intro x
  apply Prod.ext <;> simp only [inverse, apply] <;> field_simp <;> ring

def equiv (ha : A.a ≠ 0) (hr : A.r ≠ 0) :
    (ℂ × ℂ) ≃ₘ⟮𝓘(ℂ, ℂ × ℂ), 𝓘(ℂ, ℂ × ℂ)⟯ (ℂ × ℂ) where
  toEquiv := ⟨A.apply, A.inverse.apply, A.inverse_left ha hr, A.inverse_right ha hr⟩
  contMDiff_toFun := A.contDiff.contMDiff
  contMDiff_invFun := A.inverse.contDiff.contMDiff

theorem r_ne_zero {c d : ℂ} (he : A.r * c = d * star A.a * A.a)
    (hd : d ≠ 0) (ha : A.a ≠ 0) : A.r ≠ 0 :=
  left_ne_zero_of_mul (he.symm ▸ mul_ne_zero (mul_ne_zero hd (star_ne_zero.mpr ha)) ha)

theorem r_eq_zero {c d : ℂ} (he : A.r * c = d * star A.a * A.a)
    (hc : c ≠ 0) (ha : A.a = 0) : A.r = 0 := by
  rw [ha, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_right hc

theorem a_ne_zero_of_injective (hi : Injective A.apply) : A.a ≠ 0 := by
  intro hz
  have h : A.apply (A.r, -A.s) = A.apply 0 := by
    simp only [apply, hz, Prod.fst_zero, Prod.snd_zero, zero_mul, mul_zero, zero_add]
    congr 1
    ring
  have hr := congrArg Prod.fst (hi h)
  change A.r = 0 at hr
  have ht := hi (show A.apply (0, 1) = A.apply 0 by simp [apply, hr])
  simpa using congrArg Prod.snd ht

end ComplexGeometry.AffineFiberMap
