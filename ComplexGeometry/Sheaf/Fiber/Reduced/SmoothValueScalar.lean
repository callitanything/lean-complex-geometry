module

import ComplexGeometry.Sheaf.Fiber.Evaluation.FiberScalarConstant
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame

/-!
# Complex scalar multiplication and evaluation on a smooth fiber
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
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F ↥(p ⁻¹' {b})]
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b}) → M))

omit [T1Space B] [IsManifold 𝓘(ℂ) ∞ B] in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem holomorphicFirstGerm_const_smul (c : ℂ)
    (s : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D) :
    (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb
        ((show HolomorphicFunction ℂ D from ⟨fun _ ↦ c, contMDiff_const⟩) • s) =
      c • (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb s := by
  let i := Trace.incl (X := TopCat.of M) (p ⁻¹' {b})
  let d := holomorphicAdditiveMap hi
  let r : HolomorphicFunction ℂ D := ⟨fun _ ↦ c, contMDiff_const⟩
  let v : holomorphicCohomology F (p ⁻¹' {b}) 1 :=
    (evaluation (holomorphicFunctionsMap hp).ringMap
      (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M))) i
      (fun z ↦ z.property) d).app hb s
  change (evaluation (holomorphicFunctionsMap hp).ringMap
      (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M))) i
      (fun z ↦ z.property) d).app hb (r • s) = c • v
  let σ := (holomorphicFunctionsMap hp).ringMap
  let J := injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M))
  have h1 := evaluation_eq_inverseFiberEvaluation σ J b d hb (r • s)
  have h2 := evaluation_eq_inverseFiberEvaluation σ J b d hb s
  have h3 := inverseFiberEvaluation_smul σ J b hb r s
  have h4 := inverseFiberScalar_constant hp b hb c
  dsimp only [v]
  erw [h1, h3, h4, h2]
  change Sheaf.H.map (BaseMap.adjoint i d) 1
      (Sheaf.H.map ((BaseMap.inv i).map (additiveSheafMap
        (scalarEnd (SheafOfModules.unit (holomorphicStructureSheaf E M)) c))) 1 _) =
    Sheaf.H.map (additiveSheafMap (scalarEnd (SheafOfModules.unit
      (holomorphicStructureSheaf F (p ⁻¹' {b}))) c)) 1
      (Sheaf.H.map (BaseMap.adjoint i d) 1 _)
  let k := additiveSheafMap (scalarEnd (SheafOfModules.unit (holomorphicStructureSheaf E M)) c)
  let l := additiveSheafMap (scalarEnd (SheafOfModules.unit (holomorphicStructureSheaf F (p ⁻¹' {b}))) c)
  let w := (inverseFiberEvaluation σ J b).app hb s
  have hsquare : (BaseMap.inv i).map k ≫ BaseMap.adjoint i d = BaseMap.adjoint i d ≫ l :=
    (BaseMap.adjoint_square i d d k l (holomorphicAdditiveMap_scalar hi c)).symm
  exact (BaseMap.map_compose ((BaseMap.inv i).map k) (BaseMap.adjoint i d) w).trans
    ((congrArg (fun u ↦ Sheaf.H.map u 1 w) hsquare).trans
      (BaseMap.map_compose (BaseMap.adjoint i d) l w).symm)

end ComplexGeometry
