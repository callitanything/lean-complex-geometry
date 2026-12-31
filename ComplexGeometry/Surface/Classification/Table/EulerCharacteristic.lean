module

public import ComplexGeometry.Fibration.SurfaceFiber.SurfaceBetti
public import ComplexGeometry.Surface.MinimalModel.Reduction
public import ComplexGeometry.Surface.MinimalModel.Square
public import ComplexGeometry.Surface.Classification.Basic

/-!
# Topological Euler characteristic and point contractions
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti Module

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem IsClassVII.eulerChar_eq_secondBetti (h : IsClassVII E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = (bettiNumber X 2).toNat := by
  have he := surface_eulerChar (M := X) h.1.dimension
  simpa [h.2.2] using he

theorem IsClassVII.eulerChar_nonneg (h : IsClassVII E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 ≤ eulerChar X := by
  exact (Int.natCast_nonneg _).trans_eq h.eulerChar_eq_secondBetti.symm

namespace MinimalModel

variable (M : MinimalModel E X)

/-- A point contraction lowers the topological Euler characteristic by one. -/
theorem eulerChar_eq :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    eulerChar X = eulerChar M.Space + M.steps := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
  change eulerChar X = eulerChar M.Space + M.steps
  rw [surface_eulerChar M.finrank,surface_eulerChar M.finrank,
    M.firstBettiNumber_eq,M.steps_eq,Nat.cast_add,add_assoc]

/-- The sum of the canonical square and the topological Euler characteristic
does not depend on the choice of contraction sequence. -/
theorem canonicalSquare_add_eulerChar :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    canonicalSquare X M.finrank + eulerChar X =
      canonicalSquare M.Space M.finrank + eulerChar M.Space := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
  change canonicalSquare X M.finrank + eulerChar X =
    canonicalSquare M.Space M.finrank + eulerChar M.Space
  rw [M.eulerChar_eq,M.canonicalSquare_eq]
  omega

end MinimalModel

end ComplexGeometry
