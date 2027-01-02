module

import ComplexGeometry.Topology.Betti.BettiDuality
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

/-! # Euler characteristic from Betti numbers -/

public noncomputable section

open Module TauCeti CategoryTheory AlgebraicTopology
open scoped BigOperators Manifold ContDiff

namespace ComplexGeometry

/-- The alternating finite sum of the extended Betti numbers. An infinite Betti number contributes
zero through `ENat.toNat`. If the support of the summand is infinite, `finsum` is zero. -/
@[expose] def topologicalEulerChar (X : Type*) [TopologicalSpace X] : ℤ :=
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (bettiNumber X i).toNat

/-- On a space of finite CW type in `Type`, the Betti-number expression is the Euler characteristic
of a finite CW model. The space lies in `Type`, matching the rational-homology comparison used
for the Betti numbers. -/
theorem topologicalEulerChar_eq_eulerChar (X : Type) [TopologicalSpace X] [FiniteCWType X] :
    topologicalEulerChar X = TauCeti.eulerChar X := by
  rw [TauCeti.eulerChar_eq_finsum_finrank_singularHomology X ℚ]
  unfold topologicalEulerChar
  congr 1
  funext i
  rw [bettiNumber_finiteCW, ENat.toNat_natCast]

/-- For a Hausdorff space charted on a finite-dimensional real normed space, the Euler expression
is the alternating sum of Betti numbers through the model dimension. An infinite Betti number
contributes zero through `ENat.toNat`. Compactness and smoothness are not required. -/
theorem topologicalEulerChar_eq_sum_bettiNumber {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (X : Type*) [TopologicalSpace X] [T2Space X]
    [ChartedSpace E X] :
    topologicalEulerChar X = ∑ i ∈ Finset.range (finrank ℝ E + 1),
      (-1 : ℤ) ^ i * (bettiNumber X i).toNat := by
  unfold topologicalEulerChar
  simp_rw [bettiNumber_toNat]
  exact ModuleCat.finsum_neg_one_pow_finrank_eq_sum_range (N := finrank ℝ E + 1)
    (fun i hi ↦ isZero_singularHomology_of_lt (E := E) (M := X)
      Singular.integerCoefficients rfl (by omega))

end ComplexGeometry
