module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Dividing an integral character by the generator of its image
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

variable {A : Type*} [AddCommGroup A]

/-- No finite generation of the source is required. -/
theorem exists_primitive_integer_multiple {f : A →+ ℤ} (hf : f ≠ 0) :
    ∃ (g : A →+ ℤ) (z : A) (d : ℤ), g z = 1 ∧ d ≠ 0 ∧ f = d • g := by
  obtain ⟨t,ht⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp
    (inferInstance : IsAddCyclic f.range)
  have h (x : A) : ∃ m : ℤ, t.val * m = f x := by
    have hm : f.rangeRestrict x ∈ AddSubgroup.zmultiples t := by
      rw [ht]
      exact AddSubgroup.mem_top _
    obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
    exact ⟨m,by rw [mul_comm,← smul_eq_mul]; exact congrArg Subtype.val hm⟩
  choose m hm using h
  have ht0 : t.val ≠ 0 := by
    intro hz
    apply hf
    ext x
    exact (hm x).symm.trans (by rw [hz,zero_mul]; rfl)
  let g : A →+ ℤ :=
    { toFun := m
      map_zero' := mul_left_cancel₀ ht0 (by rw [hm,map_zero,mul_zero])
      map_add' := fun x y ↦ mul_left_cancel₀ ht0 (by rw [hm,map_add,mul_add,hm,hm]) }
  obtain ⟨z,hz⟩ := t.property
  refine ⟨g,z,t.val,mul_left_cancel₀ ht0 ?_,ht0,?_⟩
  · change t.val * m z = _
    rw [hm,hz,mul_one]
  · ext x
    exact (hm x).symm

end ComplexGeometry
