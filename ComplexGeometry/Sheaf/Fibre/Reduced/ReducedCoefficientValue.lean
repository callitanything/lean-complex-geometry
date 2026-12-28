module

public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicReducedValue
public import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientFirstToHolomorphic
public import ComplexGeometry.Sheaf.Coefficient.Module.ModuleCoefficientValue

/-!
# Fibrewise comparison on the reduced fibre without regularity assumptions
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

theorem holomorphicFirstReducedValue_coefficientFirstToHolomorphic
    (s : S (constantImage (⟨f, hf.continuous⟩ : C(M, N)) P 1).obj ⊤) :
    holomorphicFirstReducedValue hf b (coefficientFirstToHolomorphic hf c s) =
      Sheaf.H.map (constantToRestrictions E (f ⁻¹' {b}) c) 1
        (constantValue (⟨f, hf.continuous⟩ : C(M, N)) (injectiveResolution (GX (TopCat.of M) P))
          hproper b (U := ⊤) trivial s) := by
  let i := Trace.incl (X := TopCat.of M) (f ⁻¹' {b})
  have hk : constantToHolomorphic E M c ≫ (locallyExtends_inclusion E (f ⁻¹' {b})).restrictionMap =
      BaseMap.constant i P ≫ (BaseMap.push i).map (constantToRestrictions E (f ⁻¹' {b}) c) := by
    ext U s
    rfl
  change (evaluation (holomorphicFunctionsMap hf).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M))) i
    (fun z ↦ z.property) (locallyExtends_inclusion E (f ⁻¹' {b})).restrictionMap).app
    (D := ⊤) trivial (moduleCohomologyZero _ (coefficientFirstToHolomorphic hf c s)) = _
  erw [coefficientFirstToHolomorphic_apply]
  exact evaluation_coefficientSections (holomorphicFunctionsMap hf).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (injectiveResolution (holomorphicAdditiveSheaf E M)) (constantToHolomorphic E M c)
    (injectiveResolution (GX (TopCat.of M) P)) hproper b
    (locallyExtends_inclusion E (f ⁻¹' {b})).restrictionMap
    (constantToRestrictions E (f ⁻¹' {b}) c) hk trivial s

theorem holomorphicFirstReducedValue_integralFirstToHolomorphic
    (s : integralFirstSections (⟨f, hf.continuous⟩ : C(M, N)) ⊤) :
    holomorphicFirstReducedValue hf b (integralFirstToHolomorphic hf s) =
      Sheaf.H.map (constantToRestrictions E (f ⁻¹' {b}) (Int.castRingHom ℂ).toAddMonoidHom) 1
        (integralFirstValue (⟨f, hf.continuous⟩ : C(M, N)) hproper b (U := ⊤) trivial s) := by
  exact holomorphicFirstReducedValue_coefficientFirstToHolomorphic hf _ hproper b s

end ComplexGeometry
