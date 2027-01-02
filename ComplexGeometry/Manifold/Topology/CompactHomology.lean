module

import ComplexGeometry.Topology.Duality.FourManifold.IntegralTorsion
public import ComplexGeometry.Topology.Cohomology.Rational.RationalComparison
import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import ComplexGeometry.Topology.Cohomology.Integral.IntegralCohomology

/-!
# Finite generation on compact complex manifolds

The zero Betti number assumption yields actual finiteness, even if the
manifold is disconnected. The integral cohomology calculation retains
the torsion of the preceding homology group.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Singular

variable (E : Type*) (M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]

include E in
theorem moduleFinite_integralHomology_compact (n : ℕ) : Module.Finite ℤ (IntegralHomology M n) := by
  let : TauCeti.FiniteCWType M := TauCeti.ComplexManifold.finiteCWType M 𝓘(ℂ, E) (n := ∞) (by simp)
  have h := TauCeti.finite_singularHomology_int_of_finiteCWType M n
  convert h using 1

include E in
theorem finiteDimensional_rationalHomology_compact (n : ℕ) :
    FiniteDimensional ℚ (RationalHomology M n) := by
  let : TauCeti.FiniteCWType M := TauCeti.ComplexManifold.finiteCWType M 𝓘(ℂ, E) (n := ∞) (by simp)
  have h := TauCeti.finite_singularHomology_of_finiteCWType M (ModuleCat.of ℚ ℚ) n
  exact h

include E in
theorem bettiNumber_eq_finrank_rationalCohomology_compact (n : ℕ) :
    bettiNumber M n = (Module.finrank ℚ (RationalCohomology M n) : ℕ∞) := by
  let : FiniteDimensional ℚ (RationalHomology M n) := finiteDimensional_rationalHomology_compact E M n
  exact bettiNumber_eq_finrank_rationalCohomology M n

include E in
theorem finite_integralHomology_compact {n : ℕ} (hb : bettiNumber M n = 0) :
    Finite (IntegralHomology M n) := by
  let : Module.Finite ℤ (IntegralHomology M n) := moduleFinite_integralHomology_compact E M n
  exact finite_integralHomology_of_bettiNumber_eq_zero M n hb

include E in
theorem finite_integralCohomology_compact {n : ℕ} (hb : bettiNumber M (n + 1) = 0) :
    Finite (IntegralCohomology M (n + 1)) := by
  let : Module.Finite ℤ (IntegralHomology M n) := moduleFinite_integralHomology_compact E M n
  exact finite_integralCohomology_of_bettiNumber_eq_zero M n hb

end ComplexGeometry
