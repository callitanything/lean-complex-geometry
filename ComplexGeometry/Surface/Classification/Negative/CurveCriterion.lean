module

import ComplexGeometry.Surface.Intersection.Curvature.Periods
import ComplexGeometry.Surface.MinimalModel.NefCriterion
import ComplexGeometry.Surface.ProjectivePlane.RuledOrPlane
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.ProjectivePlane.Charts
import ComplexGeometry.LineBundle.Root.RootCover
import ComplexGeometry.Surface.AlgebraicDimension.Zero.SerreComparison
import ComplexGeometry.Surface.MinimalModel.Invariants
import ComplexGeometry.Surface.Period.Trace.Periods
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The curve criterion for the canonical line and the ruled or plane alternative
-/

@[expose] public noncomputable section

open Function Set ComplexGeometry Module ComplexGeometry.LineCocycle
open scoped ContDiff Manifold RiemannSphere ProjectivePlane
open ComplexGeometry.SurfaceAnalysis

namespace ComplexGeometry

set_option maxHeartbeats 2200000
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {d : finrank ℂ E = 2}

theorem canonical_curve_test (d : finrank ℂ E = 2) :
    (canonicalLine E M).IsNefOnCurves d ↔
      IsMinimalSurface E M ∧ (algebraicDimension E M ≤ 1 ∨ kodairaDimension E M ≠ ⊥) := by
  rcases canonical_curve_test_or_obstruction (X:=M) d with h | ⟨A, hp, hb⟩ | ⟨J, hJ⟩
  · exact h
  · exact (not_lt_of_ge (Curvature.full_periods_of_positive_square A hp) hb).elim
  · exact (hJ.ne' ((image_numbers d M).2.2 M J)).elim

theorem IsMinimalSurface.ruled_or_plane_of_not_isNefOnCurves (hm : IsMinimalSurface E M)
    (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (M ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) := by
  rcases rational_bundle_or_plane_or_obstruction hm hn with hr | hi | hq |
     ⟨J,hJ⟩ | ⟨L,s,hs,c,m,J,hJ⟩
  · exact Or.inl hr
  · exact Or.inr hi
  · exact (not_lt_of_ge (Potentials.twice_irregularity_le (M:=M) d) hq).elim
  · exact (hJ.ne' ((image_numbers d M).2.2 M J)).elim
  · exact (hJ.ne' ((image_numbers m.finrank m.Space).2.2 m.Space J)).elim

theorem IsMinimalSurface.ruled_or_plane_of_algebraicDimension_two (hm : IsMinimalSurface E M)
    (ha : algebraicDimension E M = 2) (hk : kodairaDimension E M = ⊥) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (M ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) := by
  apply IsMinimalSurface.ruled_or_plane_of_not_isNefOnCurves (d:=hm.dimension) hm
  intro h
  rcases ((canonical_curve_test hm.dimension).mp h).2 with hb | hb
  · rw [ha] at hb
    exact (not_le_of_gt Cardinal.one_lt_two hb).elim
  exact hb hk

end ComplexGeometry
