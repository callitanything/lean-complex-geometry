module

import ComplexGeometry.Sheaf.Fiber.Reduced.SmoothValueScalar
import ComplexGeometry.Sheaf.Fiber.Evaluation.EvaluationScalar
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame

/-!
# Evaluation of a product on a fiber with a holomorphic inclusion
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
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  {D : Opens B} (hb : b ∈ D)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F ↥(p ⁻¹' {b})]
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b}) → M))

set_option backward.isDefEq.respectTransparency false in
theorem holomorphicFirstGerm_smul (r : HolomorphicFunction ℂ D)
    (s : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D) :
    (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb (r • s) =
      r ⟨b, hb⟩ • (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb s := by
  let c : ℂ := r ⟨b, hb⟩
  let k : HolomorphicFunction ℂ D := ⟨fun _ ↦ c, contMDiff_const⟩
  let q : HolomorphicFunction ℂ D := r - k
  have hq : q ⟨b, hb⟩ = 0 := by simp [q, k, c]
  have hr : ∀ (W : Opens M)
      (v : W ≤ pre (TopCat.ofHom (⟨p, hp.continuous⟩ : C(M, B))) D)
      (t : Sec (SheafOfModules.unit (holomorphicStructureSheaf E M)) W),
      BaseMap.sec (Trace.incl (X := TopCat.of M) (p ⁻¹' {b}))
        (holomorphicAdditiveMap hi) W
        (ρ (holomorphicStructureSheaf E M) v
          (pull (holomorphicFunctionsMap hp).ringMap D q) • t) = 0 := by
    intro W v t
    change (show HolomorphicFunction F _ from (holomorphicAdditiveMap hi).hom.app (op W)
      (ρ (holomorphicStructureSheaf E M) v
        (pull (holomorphicFunctionsMap hp).ringMap D q) • t)) = 0
    ext z
    change q ⟨p z.val.val, v z.property⟩ * (show HolomorphicFunction E W from t) ⟨z.val.val, z.property⟩ = 0
    have hz : (⟨p z.val.val, v z.property⟩ : D) = ⟨b, hb⟩ := Subtype.ext z.val.property
    rw [hz, hq, zero_mul]
  have hz := evaluation_smul_eq_zero (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (Trace.incl (X := TopCat.of M) (p ⁻¹' {b})) (fun z ↦ z.property)
    (holomorphicAdditiveMap hi) hb q hr s
  change (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb (q • s) = 0 at hz
  change (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb (r • s) = c • _
  have hc := holomorphicFirstGerm_const_smul hp b hb hi c s
  dsimp only [q] at hz
  rw [sub_smul, map_sub, sub_eq_zero] at hz
  exact hz.trans hc

end ComplexGeometry
