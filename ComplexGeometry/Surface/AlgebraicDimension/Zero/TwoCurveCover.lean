module

import ComplexGeometry.LineBundle.Section.Power.HolomorphicCover
import ComplexGeometry.LineBundle.Section.Power.FlatPairNorm
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CommonTwoFrames
import ComplexGeometry.Surface.AlgebraicDimension.Zero.TwoCurveWedge
import ComplexGeometry.Surface.AlgebraicDimension.Zero.CurveCount
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedProjection
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Surface.Intersection.Curve.ZeroBettiSingular
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-! # A punctured covering from two class VII curves -/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold Module Topology
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open ComplexGeometry.LineCocycle

namespace ComplexGeometry

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {S T : Set X}

/-- Two distinct irreducible curves give a punctured covering of a class VII surface
of algebraic dimension zero with vanishing second Betti number. -/
theorem IsClassVII.hasPuncturedCover_of_two_irreducible_curves
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0) (hb : bettiNumber X 2 = 0)
    (hS : IsAnalyticHypersurface E S) (hiS : IsIrreducibleAnalyticSubset E S)
    (hT : IsAnalyticHypersurface E T) (hiT : IsIrreducibleAnalyticSubset E T)
    (hne : S ≠ T) :
    letI : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [hVII.1.dimension]; decide)
    HasPuncturedCover E X := by
  let : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [hVII.1.dimension]; decide)
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  let k := finBasisOfFinrankEq ℂ E hVII.1.dimension
  obtain ⟨b,U,hU,hu,z,hz,m,hm,hrep,hn,hall⟩ := hVII.exists_two_common_flat_frames hb
  obtain ⟨c₁,c₂,D,Q,hcover,_,_⟩ := hall hS.reducedLine hT.reducedLine
  have hs : hS.reducedSection ≠ 0 := by
    obtain ⟨x,hx⟩ := hS.isReduced_reducedSection.dense_nonzero.nonempty
    intro he
    exact hx (congrFun (congrArg Subtype.val he) x)
  have ht : hT.reducedSection ≠ 0 := by
    obtain ⟨x,hx⟩ := hT.isReduced_reducedSection.dense_nonzero.nonempty
    intro he
    exact hx (congrFun (congrArg Subtype.val he) x)
  obtain ⟨x,hx⟩ := hiS.nonempty
  obtain ⟨y,hy⟩ := hiT.nonempty
  have hxs : hS.reducedSection.val x = 0 := (hS.isReduced_reducedSection.eq_zero_iff x).mpr hx
  have hyt : hT.reducedSection.val y = 0 := (hT.isReduced_reducedSection.eq_zero_iff y).mpr hy
  have hside := D.norm_multipliers_same_side Q hcover hm hS.reducedSection hT.reducedSection hs ht x y hxs hyt
  have hd := hS.disjoint_of_irreducible_bettiNumber_eq_zero hVII.1.dimension hb hT hiS hiT hne
  have hdisj : ∀ x, hS.reducedSection.val x ≠ 0 ∨ hT.reducedSection.val x ≠ 0 := by
    intro x
    by_contra h
    push Not at h
    exact Set.disjoint_left.mp hd ((hS.isReduced_reducedSection.eq_zero_iff x).mp h.1)
      ((hT.isReduced_reducedSection.eq_zero_iff x).mp h.2)
  have hperiod : integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)) ≠ 0 := by
    rw [hrep]
    exact hn
  have hwne := hVII.two_curve_globalWedge_ne_zero hS hT hiS hiT ha hb hne D Q hcover k hm hu hz hperiod
  obtain ⟨w,hw⟩ : ∃ x, (D.globalWedge Q hcover k hS.reducedSection hT.reducedSection).val x ≠ 0 := by
    by_contra h
    apply hwne
    apply Subtype.ext
    funext x
    by_contra hx
    exact h ⟨x,hx⟩
  have htriv := hVII.anticanonical_of_two_irreducible_curves ha hb hS hiS hT hiT hne
  have hw' := D.globalWedge_ne_zero_everywhere Q hcover k hS.reducedSection hT.reducedSection htriv w hw
  have hp := D.exists_puncturedPlane_holomorphic_cover Q hcover hS.reducedSection hT.reducedSection
    hdisj hm hside k hw'
  exact LineCocycle.IntegralFlatFrames.hasPuncturedCover_of_puncturedPlane k hp

end ComplexGeometry
