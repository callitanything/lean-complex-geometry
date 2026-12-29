module

public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass

/-!
# Changing the coefficients of a real relation among integral classes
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

/-- First take the linear combination as a class of the constant real
sheaf, where arbitrary additive coefficient changes are available. -/
def realPeriodCombination : Hs (GX (TopCat.of X) ℝ) 1 :=
  ∑ i, Sheaf.H.map (coefficient (TopCat.of X) (LinearMap.toSpanSingleton ℤ ℝ (a i))) 1 (u i)

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]

theorem constantHolomorphicClass_realPeriodCombination (c : ℝ →+ ℂ) :
    constantHolomorphicClass E X c 1 (realPeriodCombination u a) =
      ∑ i, c (a i) • integralHolomorphicClass E X 1 (u i) := by
  rw [realPeriodCombination,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let k := LinearMap.toSpanSingleton ℤ ℝ (a i)
  have he : c.comp k.toAddMonoidHom = c (a i) • (Int.castRingHom ℂ).toAddMonoidHom := by
    ext
    simp [k, mul_comm]
  change Sheaf.H.map (constantToHolomorphic E X c) 1
    (Sheaf.H.map (coefficient (TopCat.of X) k) 1 (u i)) = _
  rw [← Sheaf.H.map_comp_apply,constantToHolomorphic_comp,he]
  exact constantHolomorphicClass_smul E X _ _ _ _

theorem pullback_constantHolomorphicClass (U : Opens X) {P : Type} [AddCommGroup P]
    (c : P →+ ℂ) {q : ℕ} (x : Hs (GX (TopCat.of X) P) q) :
    holomorphicCohomologyPullback (contMDiff_subtypeVal (U := U)) q
        (constantHolomorphicClass E X c q x) =
      constantHolomorphicClass E U c q
        (BaseMap.pullConstant (Trace.incl (X := TopCat.of X) (U : Set X)) P q x) :=
  BaseMap.pullSheaf_square _ _ _ _ _
    (constantToHolomorphic_natural (contMDiff_subtypeVal (U := U)) c) x

end ComplexGeometry
