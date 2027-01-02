module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-!
# A vector of pairing one with a fiber class
-/

public section

open Function

namespace ComplexGeometry

variable {G : Type*} [AddCommGroup G] [Module ℤ G] {B : LinearMap.BilinForm ℤ G}

/-- If no vector has degree one then all degrees are even, since the
canonical vector has degree minus two. Halving the degree functional
would produce a vector of square zero and odd canonical degree. -/
theorem exists_pairing_one_of_isotropic (hs : B.IsSymm) (hu : Surjective B)
    (k f : G) (hc : ∀ x, 2 ∣ B x x - B k x) (h₀ : B f f = 0) (hk : B k f = -2) :
    ∃ x, B f x = 1 := by
  by_contra! hn
  have he (x : G) : 2 * (B f x / 2) = B f x := by
    have h := hn (x + (B f x / 2) • k)
    rw [map_add,map_zsmul,zsmul_eq_mul,Int.cast_id,hs.eq f k,hk] at h
    omega
  let L : G →+ ℤ :=
    { toFun := fun x ↦ B f x / 2
      map_zero' := by simp
      map_add' := by
        intro x y
        have h := he (x + y)
        rw [map_add] at h ⊢
        have := he x
        have := he y
        omega }
  let A : G →ₗ[ℤ] ℤ :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun m x ↦ by
        have h := Int.cast_smul_eq_zsmul ℤ m x
        rw [Int.cast_id] at h
        rw [h, map_zsmul, RingHom.id_apply, smul_eq_mul] }
  obtain ⟨y,hy⟩ := hu A
  have h (x : G) : 2 * B y x = B f x := by rw [hy]; exact he x
  have hf := h f
  rw [h₀,hs.eq y f] at hf
  have hy' := h y
  have hk' := h k
  rw [hs.eq f k,hk,hs.eq y k] at hk'
  have := hc y
  omega

end ComplexGeometry
