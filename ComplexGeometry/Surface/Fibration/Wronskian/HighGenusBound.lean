module

import ComplexGeometry.Surface.Fibration.Wronskian.Intersection
import ComplexGeometry.Surface.Fibration.Wronskian.RegularFiber
import ComplexGeometry.Surface.Fibration.Intersection.MovingDegree
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Fibration.Wronskian.Coordinates
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Surface.Fibration.Divisor.NefCanonicalGenus

/-!
# The two-section bound over a curve of genus at least two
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

include ha h hk hs

theorem finrank_wronskianLine_le_one_of_high_genus (hz : canonicalSquare M d = 0)
    (hg : 2 ≤ curveGenus B) (m : ℤ) :
    let K := canonicalLine E M
    let F := (line (point b)).pullback hp
    finrank ℂ ((F.tensor (K.power m)).wronskianLine hp).sections ≤ 1 := by
  have := hs.compactSpace hp.continuous
  have := hs.connectedSpace hp.continuous
  dsimp only
  by_contra! hn
  have hw := canonical_intersection_pos_of_curve_map ha h hk hp hs hn
  rw [canonical_intersection_wronskian_add_fiber hp b, hz, mul_zero, zero_add] at hw
  exact hw.not_ge (mul_nonpos_of_nonpos_of_nonneg (by omega)
    (canonical_intersection_fiber_pos_of_nef_of_bot ha h hk hp hs b).le)

theorem finrank_canonical_add_fiber_le_two (hz : canonicalSquare M d = 0)
    (hg : 2 ≤ curveGenus B) (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b})) {m : ℕ} (hm : 0 < m) :
    finrank ℂ (((line (point b)).pullback hp).tensor ((canonicalLine E M).power m)).sections ≤ 2 := by
  let A := (canonicalLine E M).power m
  have hn : Subsingleton A.sections := by
    have hh := (plurigenus_eq_zero_iff E M m).mp ((kodairaDimension_eq_bot_iff E M).mp hk m hm)
    change Subsingleton ↥(canonicalPower E M (m : ℤ))
    rw [hh]
    infer_instance
  exact (finrank_add_fiber_le hp b hr hc d A hn).trans
    (Nat.add_le_add_right (finrank_wronskianLine_le_one_of_high_genus ha h hk hp hs b hz hg m) 1)

end ComplexGeometry
