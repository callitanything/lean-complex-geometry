module

public import ComplexGeometry.Sheaf.Constant.Restriction.CompactNeighbourhood
public import ComplexGeometry.Algebra.LinearMap.IntegralProjection
public import ComplexGeometry.Sheaf.Constant.Restriction.IntegralRelation

/-!
# A nonzero integral period vanishing on a neighbourhood
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {I : Type*} [Fintype I]
  (u : I → Hs (GX (TopCat.of X) ℤ) 1) (a : I → ℝ)
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
variable [CompactSpace X] [T2Space X]

include a u in
/-- Clear denominators after using the vanishing of a real relation on
the compact subset. The conclusion concerns an actual neighbourhood. -/
theorem exists_integralHolomorphicClass_zeroOn
    (hu : LinearIndependent ℝ fun i ↦ integralHolomorphicClass E X 1 (u i))
    {Z : Set X} (hZ : IsCompact Z) {i : I} (hi : a i ≠ 0)
    (h : BaseMap.pullConstant (Trace.incl (X := TopCat.of X) Z) ℝ 1
      (realPeriodCombination u a) = 0) :
    ∃ (b : Hs (GX (TopCat.of X) ℤ) 1) (U : Opens X),
      integralHolomorphicClass E X 1 b ≠ 0 ∧ Z ⊆ (U : Set X) ∧
      holomorphicCohomologyPullback (contMDiff_subtypeVal (U := U)) 1
        (integralHolomorphicClass E X 1 b) = 0 := by
  obtain ⟨U,hU,hv⟩ := DirectImage.exists_open_pullConstant_eq_zero hZ h
  obtain ⟨f,m,hm,hf⟩ := exists_additive_integral_values a hi
  let c := (Rat.castHom ℂ).toAddMonoidHom.comp f
  let b := ∑ i, m i • u i
  have he : integralHolomorphicClass E X 1 b =
      ∑ i, (m i : ℝ) • integralHolomorphicClass E X 1 (u i) := by
    simp only [b,map_sum,map_zsmul,Int.cast_smul_eq_zsmul]
  refine ⟨b,U,?_,hU,?_⟩
  · rw [he]
    intro hz
    exact hm (Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hu _ hz i))
  · have hc (i : I) : c (a i) = m i := by
      change (f (a i) : ℂ) = m i
      rw [hf,Rat.cast_intCast]
    have hb : constantHolomorphicClass E X c 1 (realPeriodCombination u a) =
        integralHolomorphicClass E X 1 b := by
      rw [constantHolomorphicClass_realPeriodCombination,he]
      simp only [hc,Int.cast_smul_eq_zsmul]
    rw [← hb,pullback_constantHolomorphicClass,hv,map_zero]

end ComplexGeometry
