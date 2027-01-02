module

import ComplexGeometry.Surface.Fibration.Wronskian.GenusObstruction
import ComplexGeometry.Surface.Fibration.DirectImage.SurfaceImageEuler
import ComplexGeometry.LineBundle.Cohomology.ThreeTermEuler
import ComplexGeometry.Sheaf.Comparison.Real.IrregularityBound
import ComplexGeometry.Curve.Topology.CurveHomology
import ComplexGeometry.Curve.Topology.CurveBetti
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.AlgebraicDimension.CanonicalZeroCase

/-!
# Numerical constraints from a curve of genus at least the irregularity
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2}
  (ha : algebraicDimension E X = 2)
  (h : (canonicalLine E X).IsNefOnCurves d)
  (hk : kodairaDimension E X = ⊥)
variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [CompactSpace C] [T2Space C] [Nontrivial C] {p : X → C}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hc : ∀ c, IsConnected (p ⁻¹' {c}))

include ha h hk hp hs hc

/-- Once the curve exists, its first homology supplies the lower bound
on the first Betti number. The higher vanishing uses this same fibration. -/
theorem curve_image_numbers_or_excess
    (hpos : 0 < finrank ℂ (holomorphicCohomology E X 1))
    (hl : finrank ℂ (holomorphicCohomology E X 1) ≤ curveGenus C) :
    (curveGenus C = 1 ∧ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧
      firstBettiNumber X = 2 ∧ canonicalSquare X d = 0 ∧
      finrank ℂ (holomorphicCohomology E X 2) = 0 ∧ structureEulerChar E X = 0) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  rcases curveGenus_le_one_or_excess ha h hk hp hs with hg | he
  · rcases canonical_zero_case_or_excess ha h hk with ⟨hz,_,ht,_⟩ | he
    · have hq : finrank ℂ (holomorphicCohomology E X 1) = 1 := by omega
      have he : curveGenus C = 1 := by omega
      have hc' := hp.continuous.isProperMap
      have hχ := structureEulerChar_three_terms
        (subsingleton_holomorphicCohomology_of_surface_to_curve hp hc' hc d)
      have hu : firstBettiNumber X ≤ ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) :=
        firstBetti_le_twice_irregularity E X
      have := hs.connectedSpace hp.continuous
      let := ChartedSpace.secondCountable_of_sigmaCompact E X
      have hb := firstBettiNumber_le_curve hp hs (fun c _ ↦ (hc c).isPreconnected)
      rw [firstBettiNumber_eq_two_mul_curveGenus,he] at hb
      exact Or.inl ⟨he,hq,le_antisymm (by simpa [hq] using hu) (by simpa using hb),
        hz,ht,by omega⟩
    exact Or.inr he
  exact Or.inr he

end ComplexGeometry
