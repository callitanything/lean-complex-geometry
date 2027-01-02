module

public import ComplexGeometry.Surface.Classification.Table.Columns
import ComplexGeometry.Surface.Classification.Table.BoundsByClass
import ComplexGeometry.Surface.MinimalModel.Meromorphic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Table.Membership
import ComplexGeometry.Curve.Topology.CurveBetti
import ComplexGeometry.Surface.AlgebraicDimension.DimensionBounds
import ComplexGeometry.Surface.Classification.ClassDimensions
import ComplexGeometry.Surface.Classification.PositiveDimension
import ComplexGeometry.Surface.Classification.Table.RulingDimension
import ComplexGeometry.Surface.MinimalModel.Reduction
import ComplexGeometry.Surface.Ruled.BaseBetti
import ComplexGeometry.Surface.AlgebraicDimension.One.Recognition

/-!
# Algebraic dimension and first Betti number on the original surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open Module

open scoped ENat RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) {c : SurfaceClass}

omit [ConnectedSpace X] in
/-- Each actual ruling computes the first Betti number of the source. -/
theorem firstBettiNumber_eq_of_sphere
    {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [CompactSpace B] [ConnectedSpace B] {p : M.Space → B}
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) :
    firstBettiNumber X = ((2 * curveGenus B : ℕ) : ℕ∞) :=
  M.firstBettiNumber_eq.trans (h.firstBettiNumber_eq_of_sphere.trans
    (firstBettiNumber_eq_two_mul_curveGenus B))

theorem permitsAlgebraicDimension_of_cases (h : M.HasClass c)
    (h₀ : algebraicDimension E M.Space = 0 →
      IsClassVII E M.Space ∨ IsK3Surface E M.Space ∨ IsComplexTorus E M.Space)
    (hb : algebraicDimension E M.Space = 2 →
      firstBettiNumber M.Space = ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) :
    c.PermitsAlgebraicDimension (algebraicDimension E X) := by
  rw [M.algebraicDimension_eq]
  cases c <;> simp only [HasClass] at h
  · exact h.algebraicDimension_eq_two_of_cases h₀
  · exact h.algebraicDimension_cases_of_periods hb
  · obtain ⟨g,_,hg⟩ := h
    exact hg.algebraicDimension_eq_two
  · exact h.algebraicDimension_eq_two_of_cases h₀
  · exact h.algebraicDimension_eq_two
  · exact h.algebraicDimension_eq_one_of_periods hb
  · exact h.1.algebraicDimension_cases
  · exact (show IsCompactComplexSurface E M.Space from
      ⟨inferInstance,inferInstance,inferInstance,inferInstance,M.finrank⟩).algebraicDimension_cases
  · exact h.algebraicDimension_cases
  · exact h.algebraicDimension_eq_two

theorem permitsFirstBettiNumber_of_periods (h : M.HasClass c)
    (hb : algebraicDimension E M.Space = 2 →
      firstBettiNumber M.Space = ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) :
    c.PermitsFirstBettiNumber (firstBettiNumber X) := by
  have ht := M.matches_of_hasClass h
  cases c <;> simp only [HasClass] at h <;> simp only [SurfaceClass.Matches] at ht
  · exact ht.2
  · exact ht.2
  · obtain ⟨g,hg,hr⟩ := h
    exact ⟨g,hg,M.firstBettiNumber_eq.trans hr.firstBettiNumber_eq⟩
  · exact ht.2.1
  · exact ht.2
  · exact ht.2
  · exact ht.2.1
  · exact ht.2
  · exact True.intro
  · exact ⟨_,M.firstBettiNumber_eq.trans (hb h.algebraicDimension_eq_two)⟩

end ComplexGeometry.MinimalModel
