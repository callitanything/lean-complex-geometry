module

public import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientFirstToHolomorphic
public import ComplexGeometry.Sheaf.Coefficient.Module.ModuleCoefficientValue

/-!
# Fiber values of holomorphic sections obtained from constant coefficients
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

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
  {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)

attribute [local instance] push_leftExact push_additive enough has_ext

set_option backward.isDefEq.respectTransparency false

variable {P : Type} [AddCommGroup P] (c : P →+ ℂ)

variable [T2Space M] (hproper : IsProperMap f) (b : N)
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [ChartedSpace D ↥(f ⁻¹' {b})]
  (hi : ContMDiff 𝓘(ℂ, D) 𝓘(ℂ, E) ∞ (Subtype.val : (f ⁻¹' {b}) → M))

theorem holomorphicFirstValue_coefficientFirstToHolomorphic
    (s : S (constantImage (⟨f, hf.continuous⟩ : C(M, N)) P 1).obj ⊤) :
    holomorphicFirstValue hf hi (b := b) (fun z ↦ z.property)
      (coefficientFirstToHolomorphic hf c s) =
      Sheaf.H.map (constantToHolomorphic D ↥(f ⁻¹' {b}) c) 1
        (constantValue (⟨f, hf.continuous⟩ : C(M, N)) (injectiveResolution (GX (TopCat.of M) P))
          hproper b (U := ⊤) trivial s) := by
  change (holomorphicFirstGerm hf hi (fun z ↦ z.property)).app (D := ⊤) trivial
    (moduleCohomologyZero _ (coefficientFirstToHolomorphic hf c s)) = _
  rw [coefficientFirstToHolomorphic_apply]
  exact evaluation_coefficientSections (holomorphicFunctionsMap hf).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (injectiveResolution (holomorphicAdditiveSheaf E M)) (constantToHolomorphic E M c)
    (injectiveResolution (GX (TopCat.of M) P)) hproper b (holomorphicAdditiveMap hi)
    (constantToHolomorphic D ↥(f ⁻¹' {b}) c) (constantToHolomorphic_natural hi c) trivial s

theorem holomorphicFirstValue_integralFirstToHolomorphic
    (s : integralFirstSections (⟨f, hf.continuous⟩ : C(M, N)) ⊤) :
    holomorphicFirstValue hf hi (b := b) (fun z ↦ z.property)
      (integralFirstToHolomorphic hf s) =
      Sheaf.H.map (constantToHolomorphic D ↥(f ⁻¹' {b}) (Int.castRingHom ℂ).toAddMonoidHom) 1
        (integralFirstValue (⟨f, hf.continuous⟩ : C(M, N)) hproper b (U := ⊤) trivial s) := by
  exact holomorphicFirstValue_coefficientFirstToHolomorphic hf _ hproper b hi s

end ComplexGeometry
