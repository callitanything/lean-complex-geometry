module

public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Splitting translations as maps of sets
-/

public section

open Function Set

namespace ComplexGeometry

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Choose one origin in each coset. This retraction respects translations
by the subgroup, and need not be additive. -/
theorem exists_translation_retraction (φ : G →+ H) (hφ : Function.Injective φ) :
    ∃ r : H → G, r 0 = 0 ∧ ∀ (x y : H) (g : G), x - y = φ g → r x - r y = g := by
  classical
  let q : H →+ H ⧸ φ.range := QuotientAddGroup.mk' φ.range
  have hd (x : H) : x - Quotient.out (q x) ∈ φ.range := by
    apply QuotientAddGroup.eq_iff_sub_mem.mp
    exact (Quotient.out_eq (q x)).symm
  let t (x : H) : G := Classical.choose (AddMonoidHom.mem_range.mp (hd x))
  have ht (x : H) : φ (t x) = x - Quotient.out (q x) :=
    Classical.choose_spec (AddMonoidHom.mem_range.mp (hd x))
  refine ⟨fun x ↦ t x - t 0, sub_self _, ?_⟩
  intro x y g hxy
  have hq : q x = q y := QuotientAddGroup.eq_iff_sub_mem.mpr ⟨g, hxy.symm⟩
  have ho : Quotient.out (q x) = Quotient.out (q y) := congrArg Quotient.out hq
  apply hφ
  calc
    φ ((t x - t 0) - (t y - t 0)) = φ (t x) - φ (t y) := by simp only [map_sub, sub_sub_sub_cancel_right]
    _ = (x - Quotient.out (q x)) - (y - Quotient.out (q y)) := by rw [ht, ht]
    _ = φ g := by rw [ho]; simpa only [sub_sub_sub_cancel_right] using hxy

end ComplexGeometry
