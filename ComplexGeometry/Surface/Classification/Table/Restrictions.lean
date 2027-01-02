module

import ComplexGeometry.Surface.Classification.Table.Plurigenera
import ComplexGeometry.Surface.AlgebraicDimension.Zero.Classification
import ComplexGeometry.Surface.Classification.KodairaZero.Order
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Table.Columns
public import ComplexGeometry.Surface.Classification.Table.Membership
import ComplexGeometry.Surface.MinimalModel.Invariants
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Algebraic dimension, Betti number and order in the ten classes
-/

@[expose] public noncomputable section

open Module
open scoped ContDiff Manifold

namespace ComplexGeometry.MinimalModel

open scoped ENat

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) {c : SurfaceClass}

/-- Necessary restrictions in BHPV VI, Table 10. The dimensions are
those of the source and the order is that of the minimal model. -/
theorem table_columns (h : M.HasClass c) :
    c.PermitsAlgebraicDimension (algebraicDimension E X) ∧
      c.PermitsFirstBettiNumber (firstBettiNumber X) ∧
      c.PermitsCanonicalOrder (firstBettiNumber X) (canonicalOrder E M.Space) :=
  M.table_columns_of_cases h M.minimal.classification_of_algebraicDimension_zero
    (firstBetti_eq_twice_irregularity_of_algebraicDimension_two M.finrank)

end ComplexGeometry.MinimalModel
