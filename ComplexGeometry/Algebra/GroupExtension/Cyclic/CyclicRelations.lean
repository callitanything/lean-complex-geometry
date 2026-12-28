module

public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Normal forms for an extension with cyclic quotient
-/

public section

open Function

namespace ComplexGeometry

variable {H Γ G : Type*} [Group H] [Group Γ] [Group G] {i : H →* Γ} {φ : Γ →* G}

theorem exists_conjugate_of_ker_eq_range (hk : φ.ker = i.range) (a : Γ) (x : H) :
    ∃ y : H, a * i x = i y * a := by
  have he : φ (i x) = 1 := MonoidHom.mem_ker.mp (hk ▸ (show i x ∈ i.range from ⟨x, rfl⟩))
  have hm : a * i x * a⁻¹ ∈ φ.ker := by simp [MonoidHom.mem_ker, he]
  rw [hk] at hm
  obtain ⟨y, hy⟩ := hm
  exact ⟨y, (mul_inv_eq_iff_eq_mul.mp hy.symm)⟩

theorem exists_mul_pow_of_ker_eq_range (hk : φ.ker = i.range) {a : Γ} {g : Γ} {m : ℕ}
    (hg : φ g = φ a ^ m) : ∃ x : H, g = i x * a ^ m := by
  have hm : g * (a ^ m)⁻¹ ∈ φ.ker := by simp [MonoidHom.mem_ker, hg]
  rw [hk] at hm
  obtain ⟨x, hx⟩ := hm
  exact ⟨x, mul_inv_eq_iff_eq_mul.mp hx.symm⟩

theorem exists_pow_eq_rootsOfUnity {n : ℕ} [NeZero n] {ζ : rootsOfUnity n ℂ}
    (hz : IsPrimitiveRoot (ζ.val : ℂ) n) (g : rootsOfUnity n ℂ) :
    ∃ m : ℕ, m < n ∧ g = ζ ^ m := by
  obtain ⟨m, hm, he⟩ := hz.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).mp g.property)
  exact ⟨m, hm, Subtype.ext (Units.ext he.symm)⟩

end ComplexGeometry
