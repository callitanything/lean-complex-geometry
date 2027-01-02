module

import ComplexGeometry.Algebra.Lattice.Complex.LatticePeriodPair
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-!
# Scaling a full lattice in the complex plane
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry

open Module

/-- A period pair for a nonzero complex multiple of a lattice. -/
theorem exists_scaled_periodPair (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    {a : ℂ} (ha : a ≠ 0) : ∃ P : PeriodPair, ∀ z : ℂ, a * z ∈ P.lattice ↔ z ∈ L := by
  obtain ⟨P,rfl⟩ := exists_periodPair L
  have hi : LinearIndependent ℝ ![a * P.ω₁,a * P.ω₂] := by
    apply LinearIndependent.pair_iff.mpr
    intro s t he
    apply LinearIndependent.pair_iff.mp P.indep s t
    apply mul_left_cancel₀ ha
    rw [mul_zero,mul_add,mul_smul_comm,mul_smul_comm]
    exact he
  refine ⟨⟨_,_,hi⟩,fun z ↦ ?_⟩
  rw [PeriodPair.mem_lattice,PeriodPair.mem_lattice]
  apply exists_congr
  intro m
  apply exists_congr
  intro n
  dsimp
  rw [mul_left_comm (m : ℂ),mul_left_comm (n : ℂ),← mul_add,mul_right_inj' ha]

end ComplexGeometry
