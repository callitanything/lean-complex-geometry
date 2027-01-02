module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.OrderObstruction
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Comparison.Real.SquareImaginary
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CoverObstruction

/-!
# A test for class VII using a finite cover and the adjoint bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module CategoryTheory Singular HolomorphicModule LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- Only the nonnegative Kodaira dimension case needs an adjoint test.
If the canonical bundle is torsion its order is greater than one, and
the obstruction occurs on a surface with trivial canonical bundle. -/
theorem IsMinimalSurface.classVII_or_cover_obstruction
    (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
    (hb : firstBettiNumber X = 1)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 1)
    (hg : finrank ℂ (canonicalLine E X).sections = 0) :
    IsClassVII E X ∨
    (1 < canonicalOrder E X ∧
     ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsMinimalSurface E Y ∧
      IsCoveringMap p ∧ Surjective p ∧ IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      ((∀ x, Nat.card {y : Y // p y = x} = canonicalOrder E X) ∨
       (∀ x, Nat.card {y : Y // p y = x} = canonicalOrder E X * 3)) ∧
      algebraicDimension E Y = 0 ∧ canonicalOrder E Y = 1 ∧
      firstBettiNumber X ≤ firstBettiNumber Y ∧
      ((∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E Y i)) ∨
       finrank ℂ (holomorphicCohomology E Y 2) ≠ 1 ∨
       firstBettiNumber Y + 1 < ((2 * finrank ℂ (holomorphicCohomology E Y 1) : ℕ) : ℕ∞) ∨
       (firstBettiNumber Y = 3 ∧ finrank ℂ (holomorphicCohomology E Y 1) = 2 ∧
         (¬ HasSquareImaginaryComparison E Y ∨
          ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E Y))
           (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y)),
           (∀ p : Y, ∃ (V : Opens Y) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
           (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
           finrank ℂ (moduleCohomology N 2) = 2)))) ∨
    finrank ℂ (holomorphicCohomology E X 1) < finrank ℂ ((canonicalLine E X).cohomology 1) ∨
    finrank ℂ ((canonicalLine E X).cohomology 2) = 0 ∨
    (∃ (ι : Type) (F : LineCocycle E X ι) (s : F.sections) (D : IsCompactDivisor s),
      D.IsNumericallyConnected hm.dimension ∧ F.intersectionNumber hm.dimension F = 0 ∧
      0 < finrank ℂ (((canonicalLine E X).tensor F).cohomology 2) ∧
      Subsingleton (((canonicalLine E X).tensor F).Hom (canonicalLine E X))) := by
  by_cases hk : kodairaDimension E X = ⊥
  · exact .inl ⟨⟨inferInstance,hm.hausdorff,inferInstance,inferInstance,hm.dimension⟩,hk,hb⟩
  refine .inr ((hm.torsion_or_adjoint_obstruction ha hk (by omega)).imp_left fun ht ↦ ?_)
  have ho := (isTorsion_canonicalLine_iff E X).mp ht
  have h1 : canonicalOrder E X ≠ 1 := by
    intro he
    have hK : (canonicalLine E X).IsTrivial := by
      rwa [isTrivial_iff_orderOf_eq_one, orderOf_canonicalLine]
    exact zero_ne_one (hg.symm.trans hK.finrank_eq_one)
  exact ⟨by omega,exists_cover_of_torsion_not_torus hm.dimension ha
    (by rw [hb];exact zero_lt_one) ho (fun h ↦ h1 h.canonicalOrder_eq_one)⟩

end ComplexGeometry
