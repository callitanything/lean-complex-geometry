module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# A finite upper bound on transcendence degree

It suffices to exclude algebraically independent families with one
more element than the proposed bound.
-/

public section

open Function Cardinal Algebra

namespace ComplexGeometry

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

theorem trdeg_le_nat_of_not_algebraicIndependent (r : ℕ)
    (h : ∀ x : Fin (r + 1) → A, ¬ AlgebraicIndependent K x) :
    trdeg K A ≤ (r : Cardinal) := by
  classical
  rw [trdeg]
  apply ciSup_le'
  intro s
  by_contra hn
  have hlt : (r : Cardinal) < #s.val := lt_of_not_ge hn
  have hle : ((r + 1 : ℕ) : Cardinal) ≤ #s.val := by
    simpa [Cardinal.succ_natCast, Nat.cast_add] using Order.succ_le_of_lt hlt
  have hf : Nonempty (Fin (r + 1) ↪ s.val) := Cardinal.lift_mk_le'.mp (by
    simpa [Cardinal.mk_fin] using hle)
  obtain ⟨f⟩ := hf
  exact h (Subtype.val ∘ f) (s.property.comp f f.injective)

end ComplexGeometry
