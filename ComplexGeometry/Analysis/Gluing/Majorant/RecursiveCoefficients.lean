module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Solving a system of coefficient conditions by successive extension

The condition at order n may use every preceding coefficient plus the new
one. The choice of an extension need not be unique.
-/

@[expose] public noncomputable section

open Function Finset
open scoped Topology NNReal ENNReal

namespace ComplexGeometry.SeriesMajorant

theorem exists_sequence {α : Type*} [Nonempty α] (P : (ℕ → α) → ℕ → Prop)
    (hcongr : ∀ {a b n}, (∀ k ≤ n, a k = b k) → P a n → P b n)
    (hstep : ∀ (a : ℕ → α) (n : ℕ), (∀ k < n, P a k) → ∃ x, P (update a n x) n) :
    ∃ a, ∀ n, P a n := by
  classical
  let u := Classical.arbitrary α
  let step : ∀ n : ℕ, (∀ k : ℕ, k < n → α) → α := fun n f ↦
    let a := fun k ↦ if hk : k < n then f k hk else u
    if h : ∀ k < n, P a k then (hstep a n h).choose else u
  let b (n : ℕ) := Nat.strongRecOn (motive := fun _ ↦ α) n step
  refine ⟨b,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let a := fun k ↦ if k < n then b k else u
    have he : ∀ k < n, a k = b k := fun k hk ↦ ite_eq_left hk
    have ha (k) (hk : k < n) : P a k :=
      hcongr (fun l hl ↦ (he l (lt_of_le_of_lt hl hk)).symm) (ih k hk)
    have hb : b n = (hstep a n ha).choose := by
      dsimp only [b]
      rw [Nat.strongRecOn_eq]
      change (if h : ∀ k < n, P a k then (hstep a n h).choose else u) = _
      rw [dite_eq_left ha]
    apply hcongr _ (hstep a n ha).choose_spec
    intro k hk
    rcases hk.eq_or_lt with rfl | h
    · rw [update_self,hb]
    · rw [update_of_ne h.ne, he k h]

end ComplexGeometry.SeriesMajorant
