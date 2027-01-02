module

import ComplexGeometry.Fibration.LinearSystem.PointDifference
import ComplexGeometry.Surface.Fibration.Irregular.PositiveTwist
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Fibration.Irregular.CanonicalTwists
import ComplexGeometry.Curve.RiemannRoch.EffectiveDegree

/-!
# Effective twists of degree zero over a curve of genus one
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
  [CompactSpace C] [ConnectedSpace C] [T2Space C] [Nontrivial C] {p : X → C}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hz : canonicalSquare X d = 0) (hq : finrank ℂ (holomorphicCohomology E X 1) = 1)
  (hg : curveGenus C = 1)

include ha h hk hp hs hz hq hg

/-- The line on the base can depend on the exponent. No condition is
imposed on the singular fibers. -/
theorem degree_zero_twist_or_excess {m : ℕ} (hm : 2 ≤ m) :
    (∃ (P : LineCocycle ℂ C (C × C)), P.degree = 0 ∧
      ∃ s : ((P.pullback hp).tensor ((canonicalLine E X).power m)).sections, s ≠ 0) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases he : ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)
  · exact Or.inr he
  left
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  obtain ⟨b,hr⟩ := (dense_regularValues_curve_of_isClosedMap hp hp.continuous.isProperMap.isClosedMap).nonempty
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [d,finrank_prod])
  have hv := (first_canonical_power_zero_or_excess ha h hk hp hs hz hq hm).resolve_right he
  obtain ⟨c,s,hn⟩ := exists_point_difference_twist hp hs b e hr _ hv hg
    (fun A hA ↦ (positive_twist_sections_or_excess ha h hk hp hs hz hq
      (show 0 < m by omega) (A := A) (by omega)).resolve_right he)
  exact ⟨(line (point c)).homLine (line (point b)),by simp,s,hn⟩

end ComplexGeometry
