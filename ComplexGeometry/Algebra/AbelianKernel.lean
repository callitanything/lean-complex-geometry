module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Prod

/-!
# Abelianization of finite extensions of infinite cyclic groups
-/

public section

open Function

namespace ComplexGeometry

variable {G : Type*} [Group G]

/-- A surjection onto an abelian group with finite kernel has the same
properties after factoring through the abelianization. -/
theorem abelianization_lift_finite_kernel {A : Type*} [CommGroup A]
    (f : G →* A) (hs : Surjective f) (hf : Finite f.ker) :
    Surjective (Group.Abelianization.lift f) ∧ Finite (Group.Abelianization.lift f).ker := by
  have hsurj : Surjective (Group.Abelianization.lift f) := by
    intro a
    obtain ⟨x, rfl⟩ := hs a
    exact ⟨Group.Abelianization.of x, Group.Abelianization.lift_apply_of f x⟩
  let q : f.ker → (Group.Abelianization.lift f).ker := fun x ↦
    ⟨Group.Abelianization.of x.val, by
      change (Group.Abelianization.lift f) (Group.Abelianization.of x.val) = 1
      rw [Group.Abelianization.lift_apply_of]
      exact x.property⟩
  have hq : Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := Group.Abelianization.surjective_of G y.val
    have hk : f x = 1 := by
      have hy := y.property
      change (Group.Abelianization.lift f) y.val = 1 at hy
      rw [← hx, Group.Abelianization.lift_apply_of] at hy
      exact hy
    exact ⟨⟨x, hk⟩, Subtype.ext hx⟩
  let : Finite f.ker := hf
  exact ⟨hsurj, Finite.of_surjective q hq⟩

/-- In the infinite cyclic case the induced extension splits, yielding
the complete description up to the finite summand. -/
theorem nonempty_abelianization_prod_int (f : G →* Multiplicative ℤ)
    (hs : Surjective f) (hf : Finite f.ker) :
    Finite (Group.Abelianization.lift f).ker ∧
      Nonempty (Group.Abelianization G ≃*
        Multiplicative ℤ × (Group.Abelianization.lift f).ker) := by
  classical
  obtain ⟨hφsurj, hφfin⟩ := abelianization_lift_finite_kernel f hs hf
  refine ⟨hφfin, ?_⟩
  let H := Group.Abelianization G
  let φ : H →* Multiplicative ℤ := Group.Abelianization.lift f
  obtain ⟨a, ha⟩ := hφsurj (Multiplicative.ofAdd 1)
  let s : Multiplicative ℤ →* H := zpowersHom H a
  have hsec (n : Multiplicative ℤ) : φ (s n) = n := by
    change φ (a ^ Multiplicative.toAdd n) = n
    rw [map_zpow, ha]
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd n • (1 : ℤ) = Multiplicative.toAdd n
    simp
  let j : Multiplicative ℤ × φ.ker →* H :=
    { toFun := fun v ↦ s v.1 * v.2.val
      map_one' := by simp
      map_mul' := by
        intro u v
        simp [map_mul, mul_comm, mul_left_comm, mul_assoc] }
  have hjinj : Injective j := by
    rintro ⟨n, k⟩ ⟨n', k'⟩ he
    have hn : n = n' := by
      have hh := congrArg φ he
      have hk : φ k.val = 1 := k.property
      have hk' : φ k'.val = 1 := k'.property
      simpa [j, hsec, hk, hk'] using hh
    subst n'
    have hk : (k : H) = k' := by
      apply mul_left_cancel (a := s n)
      exact he
    exact Prod.ext rfl (Subtype.ext hk)
  have hjsurj : Surjective j := by
    intro z
    let k : φ.ker := ⟨(s (φ z))⁻¹ * z, by
      change φ ((s (φ z))⁻¹ * z) = 1
      simp [hsec]⟩
    refine ⟨⟨φ z, k⟩, ?_⟩
    change s (φ z) * ((s (φ z))⁻¹ * z) = z
    simp
  exact ⟨(MulEquiv.ofBijective j ⟨hjinj, hjsurj⟩).symm⟩

end ComplexGeometry
