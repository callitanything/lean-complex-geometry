module

public import ComplexGeometry.Sheaf.Coefficient.Map.LocalCoefficientSection
import ComplexGeometry.Sheaf.Coefficient.Module.ModuleCoefficientValue
import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberGermLift

/-!
# Realization of locally constant cohomology classes by germs
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  {D : Opens B} (hb : b ∈ D)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F ↥(p ⁻¹' {b})]
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b}) → M))

attribute [local instance] push_leftExact push_additive enough has_ext

variable [T2Space M] (hpr : IsProperMap p) {P : Type} [AddCommGroup P] (c : P →+ ℂ)

set_option backward.isDefEq.respectTransparency false in
theorem holomorphicFirstGerm_localCoefficientSection
    (s : S (constantImage (⟨p, hp.continuous⟩ : C(M, B)) P 1).obj D) :
    (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb (localCoefficientSection hp c D s) =
      Sheaf.H.map (constantToHolomorphic F ↥(p ⁻¹' {b}) c) 1
        (constantValue (⟨p, hp.continuous⟩ : C(M, B)) (injectiveResolution (GX (TopCat.of M) P))
          hpr b hb s) := by
  exact evaluation_coefficientSections (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (injectiveResolution (holomorphicAdditiveSheaf E M)) (constantToHolomorphic E M c)
    (injectiveResolution (GX (TopCat.of M) P)) hpr b (holomorphicAdditiveMap hi)
    (constantToHolomorphic F ↥(p ⁻¹' {b}) c) (constantToHolomorphic_natural hi c) hb s

include hpr in
set_option backward.isDefEq.respectTransparency false in
theorem exists_localSection_of_fiberCohomology
    (x : fiberCohomology (⟨p, hp.continuous⟩ : C(M, B)) b P) :
    ∃ (V : Opens B) (hv : b ∈ V)
      (t : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) V),
      (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hv t =
        Sheaf.H.map (constantToHolomorphic F ↥(p ⁻¹' {b}) c) 1 x := by
  let J := injectiveResolution (GX (TopCat.of M) P)
  let p' : C(M, B) := ⟨p, hp.continuous⟩
  obtain ⟨V, hv, z, hz⟩ := exists_constantCycle p' J hpr b x
  refine ⟨V, hv, localCoefficientSection hp c V (project p' J V z), ?_⟩
  rw [holomorphicFirstGerm_localCoefficientSection hp b hv hi hpr c,
    constantValue_project, hz]

end ComplexGeometry
