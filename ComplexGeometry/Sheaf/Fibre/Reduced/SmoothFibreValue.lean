module

public import ComplexGeometry.Sheaf.Fibre.Reduced.SmoothFibreStructure
public import ComplexGeometry.Sheaf.Fibre.Evaluation.FibreValueMap

/-!
# Evaluation on the smooth fibre and evaluation on the fibre divisor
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

include e hd hi'

variable {D : Opens B} (hb : b ∈ D)

set_option backward.isDefEq.respectTransparency false in
theorem exists_smoothFibreValue_iso :
    ∃ u : fibreAdditiveSheaf hp b ≅ holomorphicAdditiveSheaf F ↥(p ⁻¹' {b}),
      ∀ {V : Opens B} (hv : b ∈ V)
        (s : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) V),
        Sheaf.H.map u.hom 1 (localFibreValue hp b hv s) =
          (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hv s := by
  obtain ⟨u, hu⟩ := exists_fibreAdditiveSheafIso hp b hi e hd hi'
  refine ⟨u, ?_⟩
  intro V hv s
  have h := evaluation_comp_fibre (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M))) b
    (divisorRestrictionMap (fibreDivisorSection hp b) (p ⁻¹' {b})) hv s u.hom
  have hk := congrArg (fun k ↦ (evaluation (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (Trace.incl (X := TopCat.of M) (p ⁻¹' {b})) (b := b) (fun z ↦ z.property) k).app hv s) hu
  exact h.symm.trans hk

set_option backward.isDefEq.respectTransparency false in
theorem smoothFibreValue_eq_zero_iff
    (s : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D) :
    (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb s = 0 ↔
      localFibreValue hp b hb s = 0 := by
  obtain ⟨u, hu⟩ := exists_fibreAdditiveSheafIso hp b hi e hd hi'
  exact evaluation_iso_fibre_eq_zero_iff (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M))) b
    (divisorRestrictionMap (fibreDivisorSection hp b) (p ⁻¹' {b})) hb s u
    (holomorphicAdditiveMap hi) hu

end ComplexGeometry
