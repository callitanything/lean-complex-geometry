module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Continuity

/-!
# Counting the sheets of a composite map
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

variable {X Y Z : Type*} {p : Y → X} {q : Z → Y} {m n : ℕ}

/-- Only the sheets over the chosen point and over its inverse image
enter the calculation. -/
theorem card_fiber_comp_of_positive {x : X} (hm : 0 < m) (hn : 0 < n)
    (hp : Nat.card {y // p y = x} = m)
    (hq : ∀ y, p y = x → Nat.card {z // q z = y} = n) :
    Nat.card {z // (p ∘ q) z = x} = m * n := by
  let F := {y // p y = x}
  let : Finite F := (Nat.card_pos_iff.mp (hp.symm ▸ hm)).2
  let : Fintype F := Fintype.ofFinite F
  let G (y : F) := {z // q z = y.val}
  have he (y : F) : Nat.card (G y) = n := hq y y.property
  let (y : F) : Finite (G y) := (Nat.card_pos_iff.mp (by rw [he]; exact hn)).2
  let e : (Σ y : F, G y) ≃ {z // (p ∘ q) z = x} :=
    Equiv.sigmaSubtypeFiberEquivSubtype q (q := fun y ↦ p y = x) (fun _ ↦ Iff.rfl)
  rw [← Nat.card_congr e,Nat.card_sigma]
  simp only [he, Finset.sum_const, Finset.card_univ,← Nat.card_eq_fintype_card]
  rw [hp]
  rfl

end ComplexGeometry
