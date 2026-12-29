module

public import ComplexGeometry.Algebra.Period.BasisAction
public import ComplexGeometry.Topology.Cohomology.Rational.PeriodCup
public import ComplexGeometry.Topology.Cohomology.Rational.RankOneSign

/-!
# Absolute period area is invariant under homeomorphisms
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.RationalCohomology

open Module PeriodKernel

variable {X I : Type} [TopologicalSpace X] [Fintype I]
  [Module.Finite ℤ (IntegralHomology X 2)]
  (q : RationalCohomology X 2 ≃ₗ[ℚ] ℚ)
  (x : Basis I ℚ (RationalCohomology X 1))

/-- A homeomorphism need not preserve the chosen sign on the top group. -/
theorem abs_periodArea_pullback (e : X ≃ₜ X) (z : I → ℂ) :
    |periodArea (fun i j ↦ q (periodCup X (x i) (x j)))
      (transform (columns x (pullback e.toContinuousMap 1)) z)| =
    |periodArea (fun i j ↦ q (periodCup X (x i) (x j))) z| := by
  obtain ⟨a,ha,h⟩ := exists_sign_of_rank_one q e
  let Q := fun i j ↦ q (periodCup X (x i) (x j))
  let f := pullback e.toContinuousMap 1
  have hf (i j : I) :
      (∑ k, ∑ l, columns x f k i * columns x f l j * Q k l) = Q i j * a := by
    refine (columns_pairing x f (periodCup X) q.toLinearMap i j).trans ?_
    change q (periodCup X (f (x i)) (f (x j))) = _
    unfold f
    rw [periodCup_pullback, h, mul_comm]
  rw [periodArea_transform hf]
  rcases ha with rfl | rfl <;> simp [Q]

end ComplexGeometry.RationalCohomology
