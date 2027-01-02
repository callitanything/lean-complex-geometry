module

import ComplexGeometry.Surface.Intersection.Curvature.PositiveClass
import ComplexGeometry.LineBundle.Chern.Lifting
import ComplexGeometry.Surface.AlgebraicDimension.Zero.ResidualCase
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.LinePair.Modification.Frame
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Sheaf.Comparison.ANNS.LineCohomology
import ComplexGeometry.Sheaf.Duality.Dimensions
import ComplexGeometry.Surface.AlgebraicDimension.Zero.SerreComparison
import ComplexGeometry.Surface.LinePair.Frame.SquareFrame
import ComplexGeometry.Surface.LinePair.Modification.Obstruction
import Mathlib.Analysis.Normed.Algebra.GelfandRadius

/-!
# A positive integral class or a pair of lines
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

open ComplexGeometry.Singular
open TauCeti Bundle
open scoped Bundle
attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars
attribute [local instance] realPair diffPair

theorem integral_positive (h : finrank ℂ E = 2)
    [Subsingleton (holomorphicCohomology E M 1)]
    [Subsingleton (holomorphicCohomology E M 2)] :
    ∃ L : LineCocycle E M M, 0 < L.intersectionNumber h L := by
  let e : E ≃L[ℂ] ℂ × ℂ :=
    (LinearEquiv.ofFinrankEq (R:=ℂ) E (ℂ × ℂ) (by simp [h,finrank_prod])).toContinuousLinearEquiv
  apply Curvature.positive_from_chern e
  intro z
  let v := surfaceIntegralDuality M h
  obtain ⟨L,hL⟩ := LineCocycle.exists_firstChern_of_singularToHolomorphic_eq_zero
    (E:=E) (M:=M) (v.symm z) (Subsingleton.elim _ _)
  exact ⟨L, by rw [hL];exact v.apply_symm_apply z⟩

theorem classification_or_pair (hm : IsMinimalSurface E M) (ha : algebraicDimension E M = 0) :
    (IsClassVII E M ∨ IsK3Surface E M ∨ IsComplexTorus E M) ∨
    (Subsingleton (holomorphicCohomology E M 1) ∧
      Subsingleton (holomorphicCohomology E M 2) ∧ structureEulerChar E M = 1 ∧
      ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
        (_ : T2Space Y) (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y)
        (p : Y → M) (κ : Type) (B : LineCocycle E Y κ),
        IsModificationOffFinite E p ∧ structureEulerChar E Y = 1 ∧
        B.intersectionNumber hm.dimension B = 0 ∧ HasPairFrame B ∧
        B.holomorphicEulerChar + (B.power (-1)).holomorphicEulerChar < 2) := by
  rcases classification_or_vanishing hm ha with hc|⟨_,hq,_,h₂,_,he,_⟩
  · exact Or.inl hc
  right
  let : FiniteDimensional ℂ (holomorphicCohomology E M 1) :=
    (isCoherent_structureSheaf (E := E) (M := M)).finiteDimensional_cohomology 1
  let : FiniteDimensional ℂ (holomorphicCohomology E M 2) :=
    (isCoherent_structureSheaf (E := E) (M := M)).finiteDimensional_cohomology 2
  have hzero : Subsingleton (holomorphicCohomology E M 2) := finrank_zero_iff.mp h₂
  have hone : Subsingleton (holomorphicCohomology E M 1) := finrank_zero_iff.mp hq
  refine ⟨hone,hzero,he,?_⟩
  obtain ⟨L,hL⟩ := integral_positive (M:=M) hm.dimension
  rcases square_comparison_obstruction L hm.dimension ha hL with
    ⟨D,_,hD|⟨i,hi,hi'⟩⟩|⟨Y,t,c,z,k,hc,cy,p,κ,B,hp,hy,hs,hb,hl⟩
  · exact (hD ((image_numbers hm.dimension M).2.2 _ D)).elim
  · let ht := vanishes_line E M (model E hm.dimension) D hi
    obtain ⟨a,b,hn⟩ := hi'
    exact (hn (ht.elim a b)).elim
  · rw [he] at hy
    exact ⟨Y,t,c,z,k,hc,cy,p,κ,B,hp,hy,hs,hb,by simpa only [hy,mul_one] using hl⟩

end ComplexGeometry.SurfaceAnalysis
