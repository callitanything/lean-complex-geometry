module

import ComplexGeometry.Sheaf.Fiber.Reduced.SmoothFiberStructure
import ComplexGeometry.Sheaf.Fiber.Evaluation.FiberValueMap
public import ComplexGeometry.Sheaf.Fiber.Evaluation.LocalFiberValue

/-!
# Evaluation on the smooth fiber and evaluation on the fiber divisor
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage LineCocycle

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T1Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F ↥(p ⁻¹' {b})]
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b}) → M))
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {b})]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hi' : ∀ z : ↥(p ⁻¹' {b}), Injective
    (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) (Subtype.val : ↥(p ⁻¹' {b}) → M) z))

include hd hi'

variable {D : Opens B} (hb : b ∈ D)

set_option backward.isDefEq.respectTransparency false in
theorem exists_smoothFiberValue_iso :
    ∃ u : fiberAdditiveSheaf hp b ≅ holomorphicAdditiveSheaf F ↥(p ⁻¹' {b}),
      ∀ {V : Opens B} (hv : b ∈ V)
        (s : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) V),
        Sheaf.H.map u.hom 1 (localFiberValue hp b hv s) =
          (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hv s := by
  obtain ⟨u, hu⟩ := exists_fiberAdditiveSheafIso hp b hi hd hi'
  refine ⟨u, ?_⟩
  intro V hv s
  have h := evaluation_comp_fiber (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M))) b
    (divisorRestrictionMap (fiberDivisorSection hp b) (p ⁻¹' {b})) hv s u.hom
  have hk := congrArg (fun k ↦ (evaluation (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (Trace.incl (X := TopCat.of M) (p ⁻¹' {b})) (b := b) (fun z ↦ z.property) k).app hv s) hu
  exact h.symm.trans hk

set_option backward.isDefEq.respectTransparency false in
theorem smoothFiberValue_eq_zero_iff
    (s : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D) :
    (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb s = 0 ↔
      localFiberValue hp b hb s = 0 := by
  obtain ⟨u, hu⟩ := exists_fiberAdditiveSheafIso hp b hi hd hi'
  exact evaluation_iso_fiber_eq_zero_iff (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M))) b
    (divisorRestrictionMap (fiberDivisorSection hp b) (p ⁻¹' {b})) hb s u
    (holomorphicAdditiveMap hi) hu

end ComplexGeometry
