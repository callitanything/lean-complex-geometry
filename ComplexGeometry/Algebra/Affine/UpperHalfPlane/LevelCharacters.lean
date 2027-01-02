module

import ComplexGeometry.Algebra.Character.FixedCharacters
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealCharacters
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Real characters on a level group

A quotient by the central coordinate detects real characters if all
elements of its kernel have a positive power in the commutator subgroup.
-/

public section

open Function

namespace ComplexGeometry

variable {L A : Type*} [Group L] [AddCommGroup A]

theorem exists_character_of_powers_in_commutator (p : L →* Multiplicative A)
    (hp : Surjective p)
    (ht : ∀ x ∈ p.ker, ∃ n : ℕ, 0 < n ∧ x ^ n ∈ commutator L) (χ : RealCharacters L) :
    ∃ ψ : A →+ ℝ, ∀ x : L, ψ (p x).toAdd = χ (.ofMul x) := by
  let f : L →* Multiplicative ℝ := AddMonoidHom.toMultiplicative χ
  have hk : p.ker ≤ f.ker := by
    intro x hx
    obtain ⟨n, hn, hne⟩ := ht x hx
    have he : χ (.ofMul (x ^ n)) = 0 := Group.Abelianization.commutator_le_ker f hne
    have hz : n • χ (.ofMul x) = 0 := by simpa using he
    exact (nsmul_eq_zero_iff.mp hz).resolve_right hn.ne'
  let ψ := p.liftOfSurjective hp ⟨f, hk⟩
  refine ⟨MonoidHom.toAdditive ψ, fun x ↦ ?_⟩
  have he := (p.liftOfSurjective hp).symm_apply_apply ⟨f, hk⟩
  exact congrArg (fun z : {g : L →* Multiplicative ℝ // p.ker ≤ g.ker} ↦ (z.val x).toAdd) he

/-- An invariant character must vanish if the action on the abelian
quotient has no nonzero fixed point. -/
theorem character_eq_zero_of_level [Module.Finite ℤ A] (p : L →* Multiplicative A)
    (hp : Surjective p)
    (ht : ∀ x ∈ p.ker, ∃ n : ℕ, 0 < n ∧ x ^ n ∈ commutator L)
    (T : A →+ A) (hT : ∀ a : A, T a = a → a = 0) (χ : RealCharacters L)
    (hi : ∀ x : L, ∃ y : L, (p y).toAdd = T (p x).toAdd ∧ χ (.ofMul y) = χ (.ofMul x)) :
    χ = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_character_of_powers_in_commutator p hp ht χ
  have he : ψ = 0 := by
    apply realCharacter_eq_zero_of_no_fixed_point T hT
    intro a
    obtain ⟨x, hx⟩ := hp (.ofAdd a)
    obtain ⟨y, hy, h⟩ := hi x
    rw [← show (p x).toAdd = a from congrArg Multiplicative.toAdd hx, ← hy, hψ, hψ, h]
  apply AddMonoidHom.ext
  intro x
  exact (hψ x.toMul).symm.trans (congrArg (fun f : A →+ ℝ ↦ f (p x.toMul).toAdd) he)

end ComplexGeometry
