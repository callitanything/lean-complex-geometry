module

import ComplexGeometry.Sheaf.Fiber.Evaluation.EvaluationDivision
public import ComplexGeometry.Sheaf.Fiber.Evaluation.LocalFiberValue
import ComplexGeometry.Sheaf.Fiber.Structure.FiberTraceSequence
public import ComplexGeometry.Fibration.Parameter.FiberParameter

/-!
# A local parameter divides a section with zero fiber value
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold
open Oka Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert

namespace ComplexGeometry

open DirectImage LineCocycle

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T1Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  {D : Opens B} (hb : b ∈ D)
  (e : D ≤ (CurveDivisor.line (CurveDivisor.point b)).domain b)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M]
  (hn : ∃ x, p x ≠ b)
  [T2Space M] (hpr : IsProperMap p)

set_option backward.isDefEq.respectTransparency false in
include hpr hn e in
omit [T1Space B] in
theorem exists_division_of_localFiberValue_eq_zero
    (s : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D)
    (hs : localFiberValue hp b hb s = 0) :
    ∃ (V : Opens B) (j : V ≤ D), b ∈ V ∧
      ∃ t : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) V,
        HolomorphicModule.restrict _ j s = holomorphicRestrict j (fiberParameter b e) • t := by
  obtain ⟨hz, hex⟩ := shortExact_fiberTrace hp b hb e hn
  exact exists_local_division_of_evaluation (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M))) b hb
    (fiberParameter b e) (divisorRestrictionMap (fiberDivisorSection hp b) (p ⁻¹' {b}))
    hz hex hpr s hs

set_option backward.isDefEq.respectTransparency false in
include hn in
omit [T2Space M] in
omit [T1Space B] in
theorem localFiberValue_parameter_smul
    (s : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D) :
    localFiberValue hp b hb (fiberParameter b e • s) = 0 := by
  obtain ⟨hz, _⟩ := shortExact_fiberTrace hp b hb e hn
  change (evaluation (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (Trace.incl (X := TopCat.of M) (p ⁻¹' {b})) (b := b) (fun z ↦ z.property)
    (divisorRestrictionMap (fiberDivisorSection hp b) (p ⁻¹' {b}))).app hb
      (fiberParameter b e • s) = 0
  have hh := evaluation_eq_inverseFiberEvaluation (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M))) b
    (divisorRestrictionMap (fiberDivisorSection hp b) (p ⁻¹' {b})) hb
    (show Sec (((direct (holomorphicFunctionsMap hp).ringMap).rightDerived 1).obj
      (SheafOfModules.unit (holomorphicStructureSheaf E M))) D from fiberParameter b e • s)
  refine hh.trans ?_
  have hm := inverseFiberEvaluation_smul (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M))) b hb
    (show Coeff (holomorphicStructureSheaf ℂ B) D from fiberParameter b e)
    (show Sec (((direct (holomorphicFunctionsMap hp).ringMap).rightDerived 1).obj
      (SheafOfModules.unit (holomorphicStructureSheaf E M))) D from s)
  rw [hm, ← Sheaf.H.map_comp_apply]
  have hzero := congrArg (fun k ↦ Sheaf.H.map k 1
    ((inverseFiberEvaluation (holomorphicFunctionsMap hp).ringMap
      (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M))) b).app hb
      (show Sec (((direct (holomorphicFunctionsMap hp).ringMap).rightDerived 1).obj
        (SheafOfModules.unit (holomorphicStructureSheaf E M))) D from s))) hz
  apply hzero.trans
  simp [Sheaf.H.map_apply]

end ComplexGeometry
