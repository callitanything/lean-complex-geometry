module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.SerreComparison
import ComplexGeometry.Surface.AlgebraicDimension.CanonicalEstimate
import ComplexGeometry.Surface.AlgebraicDimension.CanonicalZeroCase
import ComplexGeometry.Surface.AlgebraicDimension.PlurigenusEstimate
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.Sheaf.Comparison.ANNS.LineCohomology
import ComplexGeometry.Sheaf.Duality.Dimensions

/-!
# Canonical growth from the intersection form
-/

@[expose] public noncomputable section

open ComplexGeometry.ANNSComparison ComplexGeometry.SerreDuality

open ComplexGeometry Module CategoryTheory TopologicalSpace ComplexGeometry.HolomorphicModule
open scoped ContDiff Manifold
open ComplexGeometry.SurfaceAnalysis

namespace ComplexGeometry

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

open ComplexGeometry.LineCocycle

variable {d : finrank ℂ E = 2}
  (ha : algebraicDimension E M = 2)
  (h : (canonicalLine E M).IsNefOnCurves d)

include ha h

theorem plurigenus_estimate_euler (hn : ¬(canonicalLine E M).IsTorsion) :
    ∀ m : ℕ, 2 ≤ m → (m : ℤ) * (m - 1) * canonicalSquare M d +
        2 * structureEulerChar E M ≤ 2 * (plurigenus E M m : ℤ) := by
  rcases plurigenus_estimate_euler_or_excess ha h hn with hc|⟨J,hJ⟩|⟨q,hq,h⟩
  · exact hc
  · exact (hJ.ne' ((image_numbers d M).2.2 M J)).elim
  · let hsub := vanishes_structure E M (model E d) (q:=q) (by omega)
    obtain ⟨a,b,hn⟩ := h
    exact (hn (hsub.elim a b)).elim

theorem kodairaDimension_two_of_canonicalSquare_pos (hp : 0 < canonicalSquare M d) :
    kodairaDimension E M = 2 := by
  rcases kodairaDimension_two_or_excess_of_canonicalSquare_pos ha h hp with hk|⟨J,hJ⟩
  · exact hk
  · exact (hJ.ne' ((image_numbers d M).2.2 M J)).elim

theorem SurfaceAnalysis.canonical_zero (hk : kodairaDimension E M = ⊥) :
    canonicalSquare M d = 0 ∧ ¬ (canonicalLine E M).IsTorsion ∧
      finrank ℂ (holomorphicCohomology E M 2) = 0 ∧
      1 ≤ finrank ℂ (holomorphicCohomology E M 1) := by
  rcases canonical_zero_case_or_excess ha h hk with hc|⟨J,hJ⟩
  · exact hc
  · exact (hJ.ne' ((image_numbers d M).2.2 M J)).elim

end ComplexGeometry
