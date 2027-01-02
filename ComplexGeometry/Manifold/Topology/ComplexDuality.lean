module

import ComplexGeometry.Topology.Duality.FourManifold.IntegralDuality
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Basic

/-!
# Poincaré duality with the complex orientation in positive dimension
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology TauCeti Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace ComplexGeometry

open Singular

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {r : ℕ} (hd : finrank ℂ E = r + 1)

omit [FiniteDimensional ℂ E] in
include hd in
theorem real_dimension_of_complex :
    finrank ℝ E = 2 * r + 2 := by
  rw [finrank_real_of_complex, hd]
  omega

variable (M) in
/-- The canonical homological orientation, indexed by real dimension. -/
def complexFundamentalOrientation : HomologicalOrientation M E (2 * r + 2) :=
  ((complexManifoldOrientation E M).reindex (finCongr (by rw [hd]; omega))).toHomologicalOrientation
    (n := 2 * r + 1) (real_dimension_of_complex hd)

variable [CompactSpace M]

include hd

theorem bettiNumber_eq_zero_iff_complex_dual_torsion (p q : ℕ) (h : p + q = 2 * r + 2) :
    bettiNumber M q = 0 ↔
      Module.IsTorsion ℤ ((TopCat.of M).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} p) :=
  bettiNumber_eq_zero_iff_dual_torsion (complexFundamentalOrientation M hd)
    (real_dimension_of_complex hd) p q h

theorem torsion_class_of_bettiNumber_eq_zero {p q : ℕ} (h : p + q = 2 * r + 2)
    (hb : bettiNumber M q = 0)
    (a : (TopCat.of M).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} p) :
    ∃ k : ℤ, k ≠ 0 ∧ k • a = 0 :=
  exists_zsmul_eq_zero_of_bettiNumber_eq_zero (complexFundamentalOrientation M hd)
    (real_dimension_of_complex hd) h hb a

theorem complex_top_pullback_eq_zero_of_bettiNumber_eq_zero
    {X F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace F X]
    [IsManifold 𝓘(ℂ,F) ∞ X] {s q : ℕ} (hF : finrank ℂ F = s + 1)
    (h : (2 * s + 2) + q = 2 * r + 2) (hb : bettiNumber M q = 0) (f : C(X,M))
    (a : (TopCat.of M).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} (2 * s + 2)) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) (2 * s + 2) a = 0 :=
  top_pullback_eq_zero_of_bettiNumber_eq_zero
    (complexFundamentalOrientation M hd) (real_dimension_of_complex hd)
    (complexFundamentalOrientation X hF) (real_dimension_of_complex hF) h hb f a

end ComplexGeometry
