module

public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Algebra.Character.ExtendedRank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# Detecting nonzero Betti numbers by real characters
-/

public section

namespace ComplexGeometry

universe u

variable {X : Type u} [TopologicalSpace X]

theorem bettiNumber_eq_rank_homology_characters (X : Type u) [TopologicalSpace X] (n : ℕ) :
    bettiNumber X n = Cardinal.toENat (Module.rank ℝ (IntegralHomology X n →+ ℝ)) := by
  have h (A : Type u) [AddCommGroup A] [m : Module ℤ A] :
      Cardinal.toENat (Module.rank ℤ A) = Cardinal.toENat (Module.rank ℝ (A →+ ℝ)) := by
    cases Subsingleton.elim (AddCommGroup.toIntModule A) m
    exact (toENat_rank_real_characters_eq_int A).symm
  exact h (IntegralHomology X n)

theorem bettiNumber_eq_zero_iff_no_character (n : ℕ) :
    bettiNumber X n = 0 ↔ ∀ L : IntegralHomology X n →+ ℝ, L = 0 := by
  rw [bettiNumber_eq_rank_homology_characters, Cardinal.toENat_eq_zero, rank_zero_iff]
  exact ⟨fun _ L ↦ Subsingleton.elim _ _, fun h ↦ ⟨fun x y ↦ (h x).trans (h y).symm⟩⟩

theorem firstBettiNumber_pos_of_character {L : FirstHomology X →+ ℝ} (hl : L ≠ 0) :
    0 < firstBettiNumber X :=
  pos_of_ne_zero (fun h ↦ hl ((bettiNumber_eq_zero_iff_no_character 1).mp h L))

end ComplexGeometry
