module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Exact order of a division point of a primitive lattice element
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

variable {A V P : Type*} [AddCommGroup A] [AddCommGroup V] [CommGroup P]

theorem orderOf_of_primitive_period (i : A →+ V) (hi : Injective i)
    (f : V →+ Additive P) (hf : f.ker = i.range)
    (u : A →+ ℤ) {a : A} (hu : u a = 1)
    {n : ℕ} {x : V} (hx : n • x = i a) :
    orderOf (f x).toMul = n := by
  have h (m : ℕ) : (f x).toMul ^ m = 1 ↔ m • x ∈ i.range := by
    rw [← hf, AddMonoidHom.mem_ker, map_nsmul]
    exact Iff.rfl
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one ((h n).mpr ⟨a,hx.symm⟩)
  · generalize he : orderOf (f x).toMul = m
    obtain ⟨b,hb⟩ := (h m).mp (he ▸ pow_orderOf_eq_one (f x).toMul)
    have hab : m • a = n • b := by
      apply hi
      rw [map_nsmul, map_nsmul, ← hx, hb, smul_comm]
    have hh := congrArg u hab
    rw [map_nsmul, map_nsmul, hu, nsmul_eq_mul, nsmul_eq_mul, mul_one] at hh
    exact Int.natCast_dvd_natCast.mp ⟨u b,hh⟩

end ComplexGeometry
