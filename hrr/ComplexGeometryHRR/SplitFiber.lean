module

public import ComplexGeometryHRR.ConjugateBundle
public import AtiyahSinger.Topology.RealComplexificationConjugation
public import Mathlib.LinearAlgebra.TensorProduct.Lift

@[expose] public section

/-! Complexifying the underlying real space separates the original
and conjugate modules. Conjugation acts on the tensor scalar. -/

noncomputable section
namespace IndexInterop

open AtiyahSinger
open scoped TensorProduct ComplexConjugate
universe u

variable {V E : Type u}
  [AddCommGroup V] [Module ℝ V]
  [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  (f : V ≃ₗ[ℝ] E)

/-- The scalar extension and the extension obtained by conjugating
both the scalar factor on the source and the scalar action on the range. -/
def splitComplex : (ℂ ⊗[ℝ] V) →ₗ[ℂ] E × Bar E :=
  let L := f.toLinearMap.liftBaseChange ℂ
  L.prod (((Bar.conjugate E).toLinearMap.comp L).comp
    (complexificationConjugation V).toLinearMap)

theorem splitComplex_tmul (z : ℂ) (v : V) :
    splitComplex f (z ⊗ₜ[ℝ] v) = (z • f v, Bar.conjugate E (conj z • f v)) := by
  simp [splitComplex, complexificationConjugation]

theorem splitComplex_reIm (v w : V) :
    splitComplex f ((complexificationReIm V).symm (v, w)) =
      (f v + Complex.I • f w, Bar.conjugate E (f v - Complex.I • f w)) := by
  rw [(complexificationReIm_properties V).2.1, map_add, splitComplex_tmul,
    splitComplex_tmul]
  simp [sub_eq_add_neg, Prod.mk_add_mk]

theorem splitComplex_apply (a : ℂ ⊗[ℝ] V) :
    let p := complexificationReIm V a
    splitComplex f a =
      (f p.1 + Complex.I • f p.2, Bar.conjugate E (f p.1 - Complex.I • f p.2)) := by
  simpa only [Prod.mk.eta, LinearEquiv.symm_apply_apply] using
    splitComplex_reIm f (complexificationReIm V a).1 (complexificationReIm V a).2

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem half_sum (a b : E) :
    (2 : ℂ)⁻¹ • ((a + b) + (a - b)) = a := by
  rw [show (a + b) + (a - b) = (2 : ℂ) • a by rw [two_smul]; abel,
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem half_difference (a b : E) :
    (2 : ℂ)⁻¹ • ((a + b) - (a - b)) = b := by
  rw [show (a + b) - (a - b) = (2 : ℂ) • b by rw [two_smul]; abel,
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

/-- The inverse recovers the two original real vectors. -/
theorem splitComplex_bijective : Function.Bijective (splitComplex f) := by
  let c := Bar.conjugate E
  let back : E × Bar E → (ℂ ⊗[ℝ] V) := fun y ↦
    (complexificationReIm V).symm
      (f.symm ((2 : ℂ)⁻¹ • (y.1 + c.symm y.2)),
        f.symm (Complex.I⁻¹ • ((2 : ℂ)⁻¹ • (y.1 - c.symm y.2))))
  have hl : Function.LeftInverse back (splitComplex f) := by
    intro z
    obtain ⟨⟨u, v⟩, rfl⟩ := (complexificationReIm V).symm.surjective z
    rw [splitComplex_reIm]
    dsimp only [back, c]
    rw [LinearEquiv.symm_apply_apply, half_sum, half_difference,
      inv_smul_smul₀ Complex.I_ne_zero, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have hr : Function.RightInverse back (splitComplex f) := by
    rintro ⟨u, v⟩
    dsimp only [back, c]
    rw [splitComplex_reIm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      smul_inv_smul₀ Complex.I_ne_zero, ← smul_add, ← smul_sub, half_sum,
      half_difference, LinearEquiv.apply_symm_apply]
  exact ⟨hl.injective, hr.surjective⟩

end IndexInterop
