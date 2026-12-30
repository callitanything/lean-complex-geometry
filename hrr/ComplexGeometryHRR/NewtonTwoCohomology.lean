module

public import ComplexGeometryHRR.NewtonTwo

@[expose] public section

/-! Evaluate the two-root Newton polynomial in the actual even cohomology ring. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory MvPolynomial
variable (X : Type) [TopologicalSpace X]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 600000 in
theorem newton_two_cohomology (c : (j : ℕ) → singularCohomology ℚ X (2 * j)) :
    singularCohomologyNewtonPowerSum ℚ X 2 c 2 =
      singularCohomologyEvenCup ℚ X 1 1 (c 1) (c 1) - (2 : ℕ) • c 2 := by
  unfold singularCohomologyNewtonPowerSum
  rw [newton_polynomial_two, map_sub, map_pow, map_mul, map_ofNat, aeval_X, aeval_X]
  change singularEvenCohomologyComponent ℚ X 2
    ((singularEvenCohomologyOf ℚ X 1 (c 1))^2 -
      2 * singularEvenCohomologyOf ℚ X 2 (c 2)) = _
  rw [pow_two, ← singularEvenCohomologyOf_cup]
  have hz : (2 : SingularEvenCohomology ℚ X) * singularEvenCohomologyOf ℚ X 2 (c 2) =
      (2 : ℕ) • singularEvenCohomologyOf ℚ X 2 (c 2) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [hz, ← map_nsmul, ← map_sub, singularEvenCohomologyComponent_of]

end IndexInterop
