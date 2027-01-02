module

public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Algebra.GroupExtension.Cyclic.AbelianKernel
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# Vanishing and cyclic quotients in first homology
-/

public section

open Function

namespace ComplexGeometry

universe u

variable (X : Type u) [TopologicalSpace X]

theorem bettiNumber_eq_zero_iff (n : ℕ) :
    bettiNumber X n = 0 ↔ Module.IsTorsion ℤ (IntegralHomology X n) := by
  rw [bettiNumber, Cardinal.toENat_eq_zero, Module.rank_eq_zero_iff_isTorsion]

theorem subsingleton_of_bettiNumber_eq_zero {n : ℕ} [Module.IsTorsionFree ℤ (IntegralHomology X n)]
    (h : bettiNumber X n = 0) : Subsingleton (IntegralHomology X n) := by
  rw [bettiNumber, Cardinal.toENat_eq_zero, rank_zero_iff] at h
  exact h

theorem bettiNumber_eq_zero_of_subsingleton (n : ℕ) [Subsingleton (IntegralHomology X n)] :
    bettiNumber X n = 0 := by
  rw [bettiNumber, Cardinal.toENat_eq_zero]
  exact Module.IsTorsion.rank_eq_zero (fun x ↦ ⟨1, Subsingleton.elim _ _⟩)

theorem subsingleton_firstHomology_of_simplyConnected [SimplyConnectedSpace X] :
    Subsingleton (FirstHomology X) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact (isAbelianization_hurewicz x).surjective.subsingleton

theorem firstBettiNumber_eq_zero_of_simplyConnected [SimplyConnectedSpace X] :
    firstBettiNumber X = 0 := by
  have := subsingleton_firstHomology_of_simplyConnected X
  exact bettiNumber_eq_zero_of_subsingleton X 1

variable {X} [PathConnectedSpace X] (o : X)

theorem subsingleton_firstHomology_iff_perfect :
    Subsingleton (FirstHomology X) ↔ commutator (FundamentalGroup X o) = ⊤ :=
  (isAbelianization_hurewicz o).subsingleton_iff

theorem firstHomology_of_finite_kernel_int (f : FundamentalGroup X o →* Multiplicative ℤ)
    (hs : Surjective f) (hf : Finite f.ker) :
    ∃ (A : Type u) (_ : AddCommGroup A), Finite A ∧ Nonempty (FirstHomology X ≃+ ℤ × A) := by
  obtain ⟨h, ⟨e⟩⟩ := nonempty_abelianization_prod_int f hs hf
  let K := (Group.Abelianization.lift f).ker
  let i := (firstHomologyEquivAbelianization o).trans (MulEquiv.toAdditive e)
  exact ⟨Additive K, inferInstance, h, ⟨i.trans (AddEquiv.prodAdditive _ _)⟩⟩

end ComplexGeometry
