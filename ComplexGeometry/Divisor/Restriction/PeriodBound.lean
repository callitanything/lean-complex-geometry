module

import ComplexGeometry.Divisor.Restriction.CoefficientKernel
import ComplexGeometry.Sheaf.Constant.Restriction.IntegralVanishing
import ComplexGeometry.Sheaf.Period.Rational.FullPeriods
import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.LineBundle.Section.Identity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Finding an integral period near the support of a divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module

variable {E ι : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {F : LineCocycle E X ι} (s : F.sections)
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X]
  [T2Space X] [CompactSpace X]

/-- Compare the real rank of the periods with twice the complex
dimension on the divisor, retaining all multiplicities. -/
theorem exists_integralPeriod_zeroOn (hs : s ≠ 0) (hc : IsPreconnected {x | s.val x = 0})
    (hb : ((2 * finrank ℂ (moduleCohomology (divisorStructureModule s) 1) : ℕ) : ℕ∞) <
      firstBettiNumber X) :
    ∃ (b : Hs (GX (TopCat.of X) ℤ) 1) (U : Opens X),
      integralHolomorphicClass E X 1 b ≠ 0 ∧ {x | s.val x = 0} ⊆ (U : Set X) ∧
      holomorphicCohomologyPullback (contMDiff_subtypeVal (U := U)) 1
        (integralHolomorphicClass E X 1 b) = 0 := by
  let Z := {x | s.val x = 0}
  have hz : IsCompact Z := (isClosed_equal s 0).isCompact
  let : CompactSpace ↥Z := isCompact_iff_compactSpace.mp hz
  let : PreconnectedSpace ↥Z := isPreconnected_iff_preconnectedSpace.mp hc
  let T := divisorCohomologyMap s 1
  let W := moduleCohomology (divisorStructureModule s) 1
  let : FiniteDimensional ℂ W := finiteDimensional_divisorModule s (trivial E X) 1
  let d := 2 * finrank ℂ W
  have h : ((d + 1 : ℕ) : ℕ∞) ≤ firstBettiNumber X := by
    rw [Nat.cast_add,Nat.cast_one]
    exact Order.add_one_le_of_lt hb
  obtain ⟨u,hu⟩ := exists_independent_integral_periods E h
  have hd : ¬ LinearIndependent ℝ
      (fun i ↦ T (integralHolomorphicClass E X 1 (u i))) := by
    intro hi
    have hh := hi.fintype_card_le_finrank
    rw [Fintype.card_fin,finrank_real_of_complex] at hh
    exact Nat.not_succ_le_self d hh
  obtain ⟨a,ha,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  apply exists_integralHolomorphicClass_zeroOn u a E hu hz hi
  apply pullConstant_real_eq_zero_of_quotient s hs rfl
  rw [constantHolomorphicClass_realPeriodCombination,map_sum]
  simp only [map_smul]
  exact ha

end ComplexGeometry.LineCocycle
