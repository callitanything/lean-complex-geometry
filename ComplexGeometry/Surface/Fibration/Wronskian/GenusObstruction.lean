module

import ComplexGeometry.Surface.Fibration.Wronskian.RegularFiberObstruction
import ComplexGeometry.Curve.Map.Genus
import ComplexGeometry.Fibration.Stein.Factorization
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves

/-!
# Bounding the genus of every curve image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
  (ha : algebraicDimension E M = 2)
  (h : (canonicalLine E M).IsNefOnCurves d)
  (hk : kodairaDimension E M = ⊥)
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p)

include ha h hp hs

include hk in
/-- The fibers of the given map need not be connected. -/
theorem curveGenus_le_one_or_excess :
    curveGenus B ≤ 1 ∨ ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases hg : curveGenus B ≤ 1
  · exact Or.inl hg
  right
  obtain ⟨C,_,_,_,_,_,_,q,r,hq,hr,_,hsq,hsr,hpr,_,hc,_⟩ :=
    exists_stein_factorization_curve hp hp.continuous.isProperMap hs
  have := hs.compactSpace hp.continuous
  have := hs.connectedSpace hp.continuous
  have := hsq.compactSpace hq.continuous
  have hm := curveGenus_le_of_surjective hr hsr
  obtain ⟨c,hc'⟩ := (dense_regularValues_curve_of_isClosedMap hq hpr.isClosedMap).nonempty
  exact exists_excess_of_high_genus_regular_fiber ha h hk hq hsq c (by omega) hc' (hc c)

theorem kodairaDimension_ne_bot_or_excess_of_high_genus (hg : 2 ≤ curveGenus B) :
    kodairaDimension E M ≠ ⊥ ∨ ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) := by
  by_cases hb : kodairaDimension E M = ⊥
  · exact Or.inr ((curveGenus_le_one_or_excess ha h hb hp hs).resolve_left (by omega))
  exact Or.inl hb

end ComplexGeometry
