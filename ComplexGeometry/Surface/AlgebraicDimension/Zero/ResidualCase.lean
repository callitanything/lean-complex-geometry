module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.SerreComparison
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Sheaf.Comparison.ANNS.LineCohomology
import ComplexGeometry.Sheaf.Duality.Dimensions
import ComplexGeometry.Surface.AlgebraicDimension.Zero.ComparisonCases
import ComplexGeometry.Surface.Period.Trace.Periods

/-!
# Reduction in algebraic dimension zero to the case of vanishing cohomology
-/

@[expose] public noncomputable section

open ComplexGeometry.ANNSComparison ComplexGeometry.SerreDuality

open ComplexGeometry Module CategoryTheory TopologicalSpace ComplexGeometry.HolomorphicModule
open scoped ContDiff Manifold
namespace ComplexGeometry.SurfaceAnalysis

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

theorem classification_or_vanishing (hm : IsMinimalSurface E M) (ha : algebraicDimension E M = 0) :
    (IsClassVII E M ∨ IsK3Surface E M ∨ IsComplexTorus E M) ∨
    (firstBettiNumber M = 0 ∧ finrank ℂ (holomorphicCohomology E M 1) = 0 ∧
      finrank ℂ (canonicalLine E M).sections = 0 ∧ finrank ℂ (holomorphicCohomology E M 2) = 0 ∧
      finrank ℂ ((canonicalLine E M).cohomology 1) = 0 ∧ structureEulerChar E M = 1 ∧
      ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E M i)) := by
  obtain ⟨h₁,h₂,hL⟩ := image_numbers hm.dimension M
  rcases hm.algebraicDimension_zero_alternatives ha with hc|hz|h|h|⟨ι,L,h₀,h⟩|⟨Y,t,c,m,k,p,n,hY,_,_,_,_,_,hy,_,bad⟩
  · exact Or.inl hc
  · exact Or.inr hz
  · exact (h.ne h₁.symm).elim
  · exact (one_ne_zero (h₂.symm.trans h)).elim
  · have hf := hL ι L
    have ht : Subsingleton (L.homLine (canonicalLine E M)).sections := h₀
    have := Module.finrank_zero_of_subsingleton (R := ℂ) (M := (L.homLine (canonicalLine E M)).sections)
    exact (h.ne' (hf.trans this)).elim
  · let : T2Space Y := hY.hausdorff
    let : CompactSpace Y := hY.compact
    let e := model E hY.dimension
    exfalso
    rcases bad with ⟨i,hi,hc⟩|ht|hirr|⟨ho,hb,hq,_⟩
    · let hsub := vanishes_structure E Y e (q:=i) (by omega)
      obtain ⟨a,b,hn⟩ := hc
      exact hn (hsub.elim a b)
    · exact ht (dual_structure E Y e)
    · exact (not_lt_of_ge (Potentials.twice_irregularity_le (M:=Y) hY.dimension)) hirr
    · have hk : (canonicalLine E Y).IsTrivial := by
        rwa [LineCocycle.isTrivial_iff_orderOf_eq_one, orderOf_canonicalLine]
      exact no_three hY.dimension hy hk hq hb

end ComplexGeometry.SurfaceAnalysis
