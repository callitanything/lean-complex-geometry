module

public import ComplexGeometry.Algebra.AbelianGroup.IntegerBasisPair
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Field.Rat

/-!
# Detecting a rational image from multiples of two integral generators
-/

public section

open Function

namespace ComplexGeometry

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℚ V]
  {g d : G} (h : IsIntegerBasisPair g d) (f : G →+ V)
  {W : Type*} [AddCommGroup W] [Module ℚ W] (l : W →ₗ[ℚ] V)

include h in
theorem IsIntegerBasisPair.surjective_of_multiples_mem_range
    (hV : ∀ v : V, ∃ (m : ℕ) (_ : 0 < m) (z : G), f z = m • v)
    {n : ℕ} (hn : 0 < n) (hg : n • f g ∈ LinearMap.range l) (hd : n • f d ∈ LinearMap.range l) :
    Function.Surjective l := by
  have hdiv (m : ℕ) (hm : 0 < m) (v : V) (hv : m • v ∈ LinearMap.range l) :
      v ∈ LinearMap.range l := by
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have hh := (LinearMap.range l).smul_mem ((m : ℚ)⁻¹) hv
    simpa only [← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, inv_mul_cancel₀ hm0, one_smul] using hh
  have hgm : f g ∈ LinearMap.range l := hdiv n hn _ hg
  have hdm : f d ∈ LinearMap.range l := hdiv n hn _ hd
  intro v
  obtain ⟨m, hm, z, hz⟩ := hV v
  obtain ⟨a, b, hab⟩ := h.exists_coords z
  have hzm : f z ∈ LinearMap.range l := by
    rw [← hab, map_add, map_zsmul, map_zsmul]
    apply (LinearMap.range l).add_mem
    · simpa only [Int.cast_smul_eq_zsmul] using (LinearMap.range l).smul_mem (a : ℚ) hgm
    · simpa only [Int.cast_smul_eq_zsmul] using (LinearMap.range l).smul_mem (b : ℚ) hdm
  exact hdiv m hm v (hz ▸ hzm)

end ComplexGeometry
