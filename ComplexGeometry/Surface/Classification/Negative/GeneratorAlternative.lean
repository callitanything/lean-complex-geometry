module

import ComplexGeometry.Surface.Intersection.RankOne.GeneratorCases
import ComplexGeometry.Surface.Ruled.NonNef
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
import ComplexGeometry.LineBundle.Root.RootCover
import ComplexGeometry.Surface.AlgebraicDimension.Zero.SerreComparison
import ComplexGeometry.Surface.MinimalModel.CurveCriterion
import ComplexGeometry.Surface.MinimalModel.Invariants
import ComplexGeometry.Surface.Period.Trace.Periods
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The generator in the case of numerical rank one
-/

@[expose] public noncomputable section

open Function Set ComplexGeometry Module ComplexGeometry.LineCocycle ComplexGeometry.CurveDivisor
open scoped ContDiff Manifold RiemannSphere
namespace ComplexGeometry.SurfaceAnalysis

set_option maxHeartbeats 1600000
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
  (hm : IsMinimalSurface E M) (ha : algebraicDimension E M = 2) (h : H.IsNefOnCurves d)
  (hp : 0 < H.intersectionNumber d H)
  (hk : (canonicalLine E M).intersectionNumber d H < 0)
  (hi : H.intersectionNumber d H * canonicalSquare M d <
    ((canonicalLine E M).intersectionNumber d H) ^ 2)

include hm in
theorem ruled_or_generator (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B) ∧
    ((firstBettiNumber M = 0 ∧ bettiNumber M 2 = 1 ∧
      finrank ℂ (holomorphicCohomology E M 1) = 0 ∧
      Subsingleton (holomorphicCohomology E M 2) ∧
      kodairaDimension E M = ⊥) ∧
      ∃ H : LineCocycle E M M, H.intersectionNumber d H = 1 ∧
        (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine) ∧
        Bijective (fun n : ℤ ↦ H.picardClass ^ n) ∧
        Nonempty ((canonicalLine E M).Iso
      (H.power ((canonicalLine E M).intersectionNumber d H))) ∧
        (((canonicalLine E M).intersectionNumber d H = -1 ∧
        finrank ℂ H.sections = 2 ∧ ∀ s : H.sections, s ≠ 0 → arithmeticGenus s = 1) ∨
          ((canonicalLine E M).intersectionNumber d H = -3 ∧
        finrank ℂ H.sections = 3 ∧ ∀ s : H.sections, s ≠ 0 →
          ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧ range i = {x | s.val x = 0})))) := by
  rcases rational_bundle_or_rank_one_or_excess hm hn with hgood | hprop | ⟨J,hbad⟩
  · exact Or.inl hgood
  · rcases rank_one_generator_cases_or_obstruction (d:=d) (hm.dimensions_of_not_canonical_nef hn).1
      hprop with hc|hiq|⟨J,hbad⟩|⟨L,s,hs,c,m,J,hbad⟩
    · exact Or.inr ⟨hprop.1,hprop.2.1,hprop.2.2,hc⟩
    · exact (not_lt_of_ge (Potentials.twice_irregularity_le (M:=M) d)) hiq |>.elim
    · exact (hbad.ne' ((image_numbers d M).2.2 M J)).elim
    · exact (hbad.ne' ((image_numbers m.finrank m.Space).2.2 m.Space J)).elim
  exact (hbad.ne' ((image_numbers d M).2.2 M J)).elim

end ComplexGeometry.SurfaceAnalysis
