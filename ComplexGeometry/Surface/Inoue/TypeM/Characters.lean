module

public import ComplexGeometry.Surface.Inoue.TypeM.Data
import ComplexGeometry.Algebra.Lattice.Complex.LatticeFunctionals
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Real eigencharacters of the translation subgroup

The nonreal multiplier has no real eigencharacter. Thus a real
eigencharacter of the lattice reads only the horizontal displacement.
-/

public section

open Function Module

namespace ComplexGeometry.InoueMData

variable (d : InoueMData)

theorem eigencharacter (φ : d.L →+ ℝ) (c : ℝ)
    (h : ∀ l, φ (d.action l) = c * φ l) :
    ∃ u : ℝ, ∀ l, φ l = u * l.val.1 := by
  obtain ⟨f,hf⟩ := (latticeRestriction_bijective d.L).surjective φ
  let A : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ) :=
    { toFun := fun x ↦ (d.a * x.1, d.b * x.2)
      map_add' := by intro x y; simp [mul_add]
      map_smul' := by
        intro r x
        ext <;> simp [Complex.real_smul] <;> ring }
  have he : f.comp A = c • f := by
    apply (latticeRestriction_bijective d.L).injective
    ext x
    change latticeRestriction d.L f (d.action x) = c * latticeRestriction d.L f x
    rw [hf, h]
  have hz (z : ℂ) : f (0,z) = 0 := by
    have hb : d.b - (c : ℂ) ≠ 0 := sub_ne_zero.mpr fun heq ↦
      d.nonreal (heq ▸ Complex.ofReal_im c)
    let w := z / (d.b - c)
    have hw : (0,z) = A (0,w) - c • ((0,w) : ℝ × ℂ) := by
      apply Prod.ext
      · simp [A]
      change z = d.b * w - c • w
      rw [Complex.real_smul, ← sub_mul, mul_div_cancel₀ _ hb]
    rw [hw, map_sub, map_smul]
    exact sub_eq_zero.mpr (DFunLike.congr_fun he (0,w))
  refine ⟨f (1,0),fun l ↦ ?_⟩
  rw [← hf]
  change f l.val = f (1,0) * l.val.1
  calc
    _ = f (l.val.1 • ((1,0) : ℝ × ℂ) + (0,l.val.2)) := by simp
    _ = _ := by rw [map_add, hz, add_zero, map_smul, smul_eq_mul, mul_comm]

end ComplexGeometry.InoueMData
