module

import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorFrameAlong
import ComplexGeometry.LineBundle.Exponential.LocalTorsion
import ComplexGeometry.Surface.AlgebraicDimension.Zero.TorsionCurve
public import ComplexGeometry.Divisor.Restriction.CoefficientKernel
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Constant.Restriction.IntegralRelation
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Curve.Divisor.Section.DivisorUnit
import ComplexGeometry.Divisor.Structure.DivisorEuler
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.LineBundle.Tensor.Local
import ComplexGeometry.Sheaf.Constant.Restriction.IntegralVanishing
import ComplexGeometry.Sheaf.Period.Rational.FullPeriods
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Period restriction to an effective divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle
open CategoryTheory Opposite
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} (s : F.sections)

/-- A nonzero real combination of independent integral holomorphic classes
cannot vanish on the support of a nonempty effective divisor. -/
theorem realPeriodCombination_restrict_ne_zero {I : Type} [Fintype I]
    (d : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
    (ha : algebraicDimension E X = 0) (hχ : structureEulerChar E X = 0)
    (hs : s ≠ 0) (hz : ∃ x, s.val x = 0)
    (u : I → Hs (GX (TopCat.of X) ℤ) 1) (a : I → ℝ)
    (hu : LinearIndependent ℝ fun i ↦ integralHolomorphicClass E X 1 (u i))
    (i : I) (hi : a i ≠ 0) :
    BaseMap.pullConstant (Trace.incl (X := TopCat.of X) {x | s.val x = 0}) ℝ 1
      (realPeriodCombination u a) ≠ 0 := by
  intro hrel
  let Z := {x | s.val x = 0}
  have hzc : IsCompact Z := (isClosed_equal s 0).isCompact
  obtain ⟨b,V,hb',hV,hres⟩ := exists_integralHolomorphicClass_zeroOn u a E hu hzc hi hrel
  obtain ⟨T,hcT,ho,hTU⟩ := exists_torsion_trivialOn_of_integralPeriod hb' hres (n := 3) (by decide)
  have hTiU : ((T.power (-1)).restrict V).IsTrivial := by
    change ((T.power (-1)).pullback (contMDiff_subtypeVal (U := V))).IsTrivial
    rw [pullback_power]
    exact (T.restrict V).isTrivial_power hTU (-1)
  obtain ⟨eT⟩ := trivial_divisorModule_of_isTrivial_restrict (s := s) (K := T) hV hTU
  obtain ⟨eTi⟩ := trivial_divisorModule_of_isTrivial_restrict (s := s) (K := T.power (-1)) hV hTiU
  let : FiniteDimensional ℂ (moduleCohomology (divisorStructureModule s) 0) :=
    finiteDimensional_divisorModule s (trivial E X) 0
  obtain ⟨x,hx⟩ := hz
  have hpos : 0 < finrank ℂ (moduleCohomology (divisorStructureModule s) 0) :=
    finrank_pos_iff.mpr (nontrivial_of_ne (divisorOne s) 0 (divisorOne_ne_zero s hx))
  have hT : 0 < finrank ℂ (moduleCohomology (divisorModule s T) 0) := by
    rw [← (moduleCohomologyEquiv 0 eT).finrank_eq]; exact hpos
  have hTi : 0 < finrank ℂ (moduleCohomology (divisorModule s (T.power (-1))) 0) := by
    rw [← (moduleCohomologyEquiv 0 eTi).finrank_eq]; exact hpos
  exact not_both_torsion_restrictions d hb ha hχ hs hcT ho ⟨hT,hTi⟩

/-- A nonzero integral holomorphic class has nonzero real restriction. -/
theorem integralPeriod_restrict_real_ne_zero
    (d : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
    (ha : algebraicDimension E X = 0) (hχ : structureEulerChar E X = 0)
    (hs : s ≠ 0) (hz : ∃ x, s.val x = 0)
    (b : Hs (GX (TopCat.of X) ℤ) 1) (hn : integralHolomorphicClass E X 1 b ≠ 0) :
    BaseMap.pullConstant (Trace.incl (X := TopCat.of X) {x | s.val x = 0}) ℝ 1
      (Sheaf.H.map (ANNS.ChapterII.OrderedCech.TopologicalComparison.coefficient (TopCat.of X)
        (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap) 1 b) ≠ 0 := by
  let u : Fin 1 → Hs (GX (TopCat.of X) ℤ) 1 := fun _ ↦ b
  let a : Fin 1 → ℝ := fun _ ↦ 1
  have hu : LinearIndependent ℝ (fun i ↦ integralHolomorphicClass E X 1 (u i)) := by
    apply linearIndependent_unique_iff.mpr
    exact hn
  have h := realPeriodCombination_restrict_ne_zero s d hb ha hχ hs hz u a hu 0 (by simp [a])
  have hk : LinearMap.toSpanSingleton ℤ ℝ (1 : ℝ) =
      (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap := by
    ext
    simp
  have he : realPeriodCombination u a =
      Sheaf.H.map (ANNS.ChapterII.OrderedCech.TopologicalComparison.coefficient (TopCat.of X)
        (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap) 1 b := by
    simp [realPeriodCombination,u,a,hk]
  rw [he] at h
  exact h

/-- Under the numerical hypotheses, restriction to a nonempty connected divisor is injective in degree one. -/
theorem divisorCohomologyMap_injective_of_torsion_obstruction
    (d : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
    (ha : algebraicDimension E X = 0) (hχ : structureEulerChar E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 1)
    (hb₁ : 1 ≤ firstBettiNumber X) (hs : s ≠ 0)
    (hc : IsPreconnected {x | s.val x = 0}) (hz : ∃ x, s.val x = 0) :
    Function.Injective (divisorCohomologyMap s 1) := by
  let Z := {x | s.val x = 0}
  have hzc : IsCompact Z := (isClosed_equal s 0).isCompact
  let : CompactSpace ↥Z := isCompact_iff_compactSpace.mp hzc
  let : PreconnectedSpace ↥Z := isPreconnected_iff_preconnectedSpace.mp hc
  have hone : ((1 : ℕ) : ℕ∞) ≤ firstBettiNumber X := by simpa using hb₁
  obtain ⟨u,hu⟩ := exists_independent_integral_periods E hone
  have hmap : divisorCohomologyMap s 1 ≠ 0 := by
    intro hm
    let a : Fin 1 → ℝ := fun _ ↦ 1
    have hrel : BaseMap.pullConstant (Trace.incl (X := TopCat.of X) Z) ℝ 1
        (realPeriodCombination u a) = 0 := by
      apply pullConstant_real_eq_zero_of_quotient s hs rfl
      rw [constantHolomorphicClass_realPeriodCombination, map_sum]
      simp only [map_smul, hm, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero]
    obtain ⟨x,hx⟩ := hz
    exact (realPeriodCombination_restrict_ne_zero s d hb ha hχ hs ⟨x,hx⟩ u a hu 0
      (by simp [a])) hrel
  have hu0 : integralHolomorphicClass E X 1 (u 0) ≠ 0 := hu.ne_zero 0
  have hspan := (finrank_eq_one_iff_of_ne_zero' _ hu0).mp hq
  have hn : divisorCohomologyMap s 1 (integralHolomorphicClass E X 1 (u 0)) ≠ 0 := by
    intro hzero
    apply hmap
    ext v
    obtain ⟨c, rfl⟩ := hspan v
    simp [hzero]
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro v hv
  obtain ⟨c, rfl⟩ := hspan v
  change divisorCohomologyMap s 1 (c • integralHolomorphicClass E X 1 (u 0)) = 0 at hv
  rw [map_smul, smul_eq_zero] at hv
  rcases hv with hc | hc
  · simp [hc]
  · exact (hn hc).elim

end ComplexGeometry.LineCocycle
