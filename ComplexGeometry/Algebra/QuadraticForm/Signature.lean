module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Basic.Real.Basic

/-!
# Forms with one positive square
-/

public section

namespace ComplexGeometry
open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (B : LinearMap.BilinForm ℝ V)

/-- Let `B` be a bilinear form, not necessarily symmetric, with `B v v > 0` and `B a a < 0` for
every nonzero `a` with `B a v = 0`. Then the quadratic form `a ↦ B a a` has signature
`(1, dim V - 1)`. -/
theorem signature_of_neg_on_orthogonal {v : V} (hv : 0 < B v v)
    (hn : ∀ a, B a v = 0 → a ≠ 0 → B a a < 0) :
    sigPos B.toQuadraticMap = 1 ∧ sigNeg B.toQuadraticMap + 1 = finrank ℝ V := by
  have hv₀ : v ≠ 0 := by
    rintro rfl
    simp at hv
  let K := LinearMap.ker (B.flip v)
  have hK : finrank ℝ V ≤ finrank ℝ K + 1 := by
    have h := (B.flip v).finrank_range_add_finrank_ker
    have h₁ : finrank ℝ (LinearMap.range (B.flip v)) ≤ 1 :=
      (Submodule.finrank_le _).trans (finrank_self ℝ).le
    change _ ≤ finrank ℝ (LinearMap.ker (B.flip v)) + 1
    omega
  have hp : 1 ≤ sigPos B.toQuadraticMap := by
    have hd : (B.toQuadraticMap.restrict (ℝ ∙ v)).PosDef := by
      rintro ⟨w, hw⟩ hw₀
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have hc : c ≠ 0 := by
        rintro rfl
        exact hw₀ (Subtype.ext (zero_smul ℝ v))
      change 0 < B (c • v) (c • v)
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      exact mul_pos (mul_self_pos.mpr hc) hv
    have h := le_sigPos_of_posDef _ hd
    rwa [finrank_span_singleton hv₀] at h
  have hq : finrank ℝ K ≤ sigNeg B.toQuadraticMap := by
    refine le_sigNeg_of_negDef _ ?_
    rintro ⟨w, hw⟩ hw₀
    change 0 < -(B w w)
    exact neg_pos.mpr (hn w hw fun h ↦ hw₀ (Subtype.ext h))
  have ht := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := B.toQuadraticMap)
  omega

end ComplexGeometry
