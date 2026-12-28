module

public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# Detecting finite summands of integral homology by the Betti number
-/

public section

open Module

namespace ComplexGeometry

theorem finite_summand_of_bettiNumber {X A B : Type*} [TopologicalSpace X] {n : ℕ}
    [AddCommGroup A] [AddCommGroup B] [Module.Finite ℤ A] [Module.Finite ℤ B]
    (e : IntegralHomology X n ≃+ A × B) (h : bettiNumber X n = finrank ℤ A) :
    Finite B := by
  rw [bettiNumber_eq_of_equiv_finite X e, Nat.cast_inj] at h
  have hle : finrank ℤ A + finrank ℤ B ≤ finrank ℤ (A × B) := by
    simpa only [← finrank_eq_rank, Cardinal.lift_natCast, ← Nat.cast_add, Nat.cast_le] using
      lift_rank_add_lift_rank_le_rank_prod ℤ A B
  exact Module.finite_of_fg_torsion B (Module.finrank_eq_zero_iff_isTorsion.mp
    (show finrank ℤ B = 0 by omega))

end ComplexGeometry
