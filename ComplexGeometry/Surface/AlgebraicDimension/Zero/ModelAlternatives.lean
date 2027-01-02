module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.ComparisonCases
import ComplexGeometry.Surface.AlgebraicDimension.Zero.MinimalModels
import ComplexGeometry.Surface.MinimalModel.Reduction
import ComplexGeometry.Surface.MinimalModel.Cohomology
import ComplexGeometry.Surface.AlgebraicDimension.One.Recognition
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Comparison.Real.SquareImaginary
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.MinimalModel.Invariants
import ComplexGeometry.Torus.FirstBetti
import ComplexGeometry.Manifold.Canonical.Ring.Truncation

/-!
# The tests on an arbitrary minimal model in algebraic dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module CategoryTheory Singular HolomorphicModule LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- The numerical invariants on the source distinguish the three types
of the target. The line bundles and the covers in the remaining tests
are on the minimal model, which is arbitrary. -/
theorem MinimalModel.algebraicDimension_zero_alternatives
    (M : MinimalModel E X) (ha : algebraicDimension E X = 0) :
    ((IsClassVII E M.Space ∧ kodairaDimension E X = ⊥ ∧ firstBettiNumber X = 1) ∨
      (kodairaDimension E X = 0 ∧ canonicalOrder E M.Space = 1 ∧
        ((IsK3Surface E M.Space ∧ firstBettiNumber X = 0) ∨
         (IsComplexTorus E M.Space ∧ firstBettiNumber X = 4)))) ∨
    (firstBettiNumber X = 0 ∧ Module.finrank ℂ (holomorphicCohomology E X 1) = 0 ∧
      plurigenus E X 1 = 0 ∧ Module.finrank ℂ (holomorphicCohomology E X 2) = 0 ∧
      Module.finrank ℂ ((canonicalLine E M.Space).cohomology 1) = 0 ∧ structureEulerChar E X = 1 ∧
      ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E M.Space i)) ∨
    Module.finrank ℂ (holomorphicCohomology E X 1) < Module.finrank ℂ ((canonicalLine E M.Space).cohomology 1) ∨
    Module.finrank ℂ ((canonicalLine E M.Space).cohomology 2) = 0 ∨
    (∃ (μ : Type) (B : LineCocycle E M.Space μ), Subsingleton (B.Hom (canonicalLine E M.Space)) ∧
      0 < Module.finrank ℂ (B.cohomology 2)) ∨
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → M.Space) (n : ℕ),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧ (∀ x, Nat.card {y : Y // p y = x} = n) ∧
      (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = canonicalOrder E M.Space ∨ n = canonicalOrder E M.Space * 3) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      ((∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E Y i)) ∨
       Module.finrank ℂ (holomorphicCohomology E Y 2) ≠ Module.finrank ℂ (canonicalLine E Y).sections ∨
       firstBettiNumber Y + 1 < ((2 * Module.finrank ℂ (holomorphicCohomology E Y 1) : ℕ) : ℕ∞) ∨
       (canonicalOrder E Y = 1 ∧ firstBettiNumber Y = 3 ∧
        Module.finrank ℂ (holomorphicCohomology E Y 1) = 2 ∧
        (¬ HasSquareImaginaryComparison E Y ∨
         ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E Y))
           (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y)),
           (∀ p : Y, ∃ (V : Opens Y) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
           (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
           2 ≤ Module.finrank ℂ (moduleCohomology N 2)))) := by
  have hp : plurigenus E X 1 = Module.finrank ℂ (canonicalLine E M.Space).sections := by
    rw [M.plurigenus_eq,plurigenus,Nat.cast_one,← canonicalLine_sections,power_one]
  rw [M.firstBettiNumber_eq,M.kodairaDimension_eq,M.finrank_holomorphicCohomology_eq 1,
    M.finrank_holomorphicCohomology_eq 2,hp,M.structureEulerChar_eq]
  refine (M.minimal.algebraicDimension_zero_alternatives
    (M.algebraicDimension_eq_zero ha)).imp_left ?_
  rintro (h|h|h)
  · exact .inl ⟨h,h.2⟩
  · exact .inr ⟨h.kodairaDimension_eq_zero,h.2.1,.inl ⟨h,h.firstBettiNumber_eq_zero⟩⟩
  · exact .inr ⟨h.hasTorusCover.kodairaDimension_eq_zero,h.canonicalOrder_eq_one,
      .inr ⟨h,h.firstBettiNumber_surface M.finrank⟩⟩

end ComplexGeometry
