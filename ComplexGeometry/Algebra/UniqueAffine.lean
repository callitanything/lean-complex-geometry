module

public import Mathlib.Algebra.Group.Hom.Basic

/-!
# Uniqueness of the linear and translation parts along a surjective map
-/

public section

open Function

namespace ComplexGeometry

theorem eq_affine_of_surjective {X A B : Type*} [AddGroup A] [AddGroup B]
    {p : X → A} (hp : Surjective p) {a b : (A →+ B) × B}
    (h : ∀ x, a.1 (p x) + a.2 = b.1 (p x) + b.2) : a = b := by
  have ht : a.2 = b.2 := by
    obtain ⟨x, hx⟩ := hp 0
    simpa only [hx, map_zero, zero_add] using h x
  apply Prod.ext
  · ext y
    obtain ⟨x, rfl⟩ := hp y
    apply add_right_cancel (b := a.2)
    simpa only [ht] using h x
  · exact ht

end ComplexGeometry
