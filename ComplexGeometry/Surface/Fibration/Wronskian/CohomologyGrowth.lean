module

import ComplexGeometry.Surface.Fibration.Wronskian.HighGenusBound
import ComplexGeometry.Surface.Fibration.Wronskian.TwistedEstimate
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Fibration.Divisor.NefCanonicalGenus
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection

/-!
# Top cohomology forced by a curve of high genus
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
  [T2Space B] [Nontrivial B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p) (b : B)

include hs
omit [T2Space B] in
theorem fiber_line_square_zero (d : finrank ℂ E = 2) :
    let F := (line (point b)).pullback hp
    F.intersectionNumber d F = 0 := by
  obtain ⟨z,hz⟩ := exists_ne b
  obtain ⟨x,rfl⟩ := hs z
  let D := IsCompactDivisor.of_dense (dense_fiberDivisorSection hp b ⟨x,hz⟩)
  exact (D.degree_eq_intersectionNumber d _).symm.trans (D.fiber_self_intersection hp b d)

include ha h hk

/-- The left side grows with the canonical power. The bound concerns the
actual top cohomology on the surface. -/
theorem second_canonical_add_fiber_lower (hz : canonicalSquare M d = 0)
    (hg : 2 ≤ curveGenus B) (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b})) {m : ℕ} (hm : 0 < m) :
    let F := (line (point b)).pullback hp
    let K := canonicalLine E M
    (2 * (m : ℤ) - 1) * K.intersectionNumber d F -
      2 * (1 + (finrank ℂ (holomorphicCohomology E M 1) : ℤ)) ≤
        2 * (finrank ℂ ((F.tensor (K.power m)).cohomology 2) : ℤ) := by
  have hh := finrank_canonical_twist_lower hz ha (fiber_line_square_zero hp hs b d) m
  have hl := finrank_canonical_add_fiber_le_two ha h hk hp hs b hz hg hr hc hm
  dsimp only at hh ⊢
  omega

theorem second_canonical_add_fiber_pos (hz : canonicalSquare M d = 0)
    (hg : 2 ≤ curveGenus B) (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b})) {m : ℕ}
    (hm : finrank ℂ (holomorphicCohomology E M 1) + 2 ≤ m) :
    let F := (line (point b)).pullback hp
    let K := canonicalLine E M
    0 < finrank ℂ ((F.tensor (K.power m)).cohomology 2) := by
  have hn : 0 < m := by omega
  have he := second_canonical_add_fiber_lower ha h hk hp hs b hz hg hr hc hn
  have hf := canonical_intersection_fiber_pos_of_nef_of_bot ha h hk hp hs b
  have hh := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hf)
    (show 0 ≤ 2 * (m : ℤ) - 1 by omega)
  dsimp only at he ⊢
  omega

end ComplexGeometry
