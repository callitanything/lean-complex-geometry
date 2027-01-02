module

import ComplexGeometry.Algebra.LinearMap.IntegralLattice
import ComplexGeometry.Algebra.AbelianGroup.PrimitiveInteger
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

/-!
# Integral unimodular pairings of positive rank one
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry

open Module

private theorem finrank_le_one_of_ker_torsion {R A : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup A] [Module R A] [Module.Finite R A]
    (f : A →ₗ[R] R) (he : LinearMap.ker f = Submodule.torsion R A) :
    finrank R A ≤ 1 := by
  have hl := f.quotKerEquivRange.finrank_eq
  rw [finrank_quotient_eq_of_le_torsion he.le] at hl
  rw [hl]
  exact (LinearMap.range f).finrank_le.trans_eq (finrank_self R)

variable {G : Type*} [AddCommGroup G] [Module ℤ G] [Module.Finite ℤ G]
  {B : LinearMap.BilinForm ℤ G} (hs : B.IsSymm) (hu : Surjective B)
  {k : G} (hk : 0 < B k k)
  (hp : ∀ x y, B k k * B x y = B k x * B k y)

include hs hu hk hp

theorem finrank_eq_one_of_pairing :
    finrank ℤ G = 1 := by
  have he : LinearMap.ker (B k) = Submodule.torsion ℤ G := by
    rw [← ker_pairing_eq_torsion B hs hu]
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro hx
      apply LinearMap.ext
      intro y
      apply mul_left_cancel₀ hk.ne'
      rw [hp,hx,zero_mul,LinearMap.zero_apply,mul_zero]
    · intro hx
      rw [hs.eq k x,hx,LinearMap.zero_apply]
  have hle := finrank_le_one_of_ker_torsion (B k) he
  have hn : finrank ℤ G ≠ 0 := by
    intro hz
    have hm : k ∈ Submodule.torsion ℤ G := by
      apply (Submodule.mem_torsion_iff (R := ℤ) k).mpr
      have ht := Module.finrank_eq_zero_iff_isTorsion.mp hz
      exact @ht k
    rw [← he,LinearMap.mem_ker] at hm
    exact hk.ne' hm
  omega

theorem exists_square_one_of_pairing :
    ∃ x : G, B x x = 1 := by
  obtain ⟨f,y,hy⟩ := exists_integer_functional_eq_one G (by
    rw [finrank_eq_one_of_pairing hs hu hk hp]
    decide)
  let g : G →ₗ[ℤ] ℤ :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun n x ↦ by
        exact (congrArg f (int_smul_eq_zsmul (inferInstance : Module ℤ G) n x)).trans
          ((f.map_zsmul n x).trans (int_smul_eq_zsmul (inferInstance : Module ℤ ℤ) n (f x)).symm) }
  obtain ⟨x,hx⟩ := hu g
  have he : B x y = 1 := (DFunLike.congr_fun hx y).trans hy
  have hprod : B x x * B y y = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hk.ne')
    calc
      _ = (B k k * B x x) * (B k k * B y y) := by ring
      _ = (B k x * B k y)^2 := by rw [hp,hp]; ring
      _ = _ := by rw [← hp,he,mul_one,mul_one]
  have hxpos : 0 ≤ B x x :=
    nonneg_of_mul_nonneg_right (by rw [hp]; exact mul_self_nonneg _) hk
  exact ⟨x,by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hprod with h | h <;> omega⟩

end ComplexGeometry
