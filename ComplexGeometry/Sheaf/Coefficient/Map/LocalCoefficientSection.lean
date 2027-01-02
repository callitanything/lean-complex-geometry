module

public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame
public import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientFirstToHolomorphic

/-!
# Local sections induced by constant coefficients
-/

@[expose] public noncomputable section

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

variable {P : Type} [AddCommGroup P] (c : P →+ ℂ)
  {U V : Opens N}

/-- The cohomology map on any open set of the base. -/
def localCoefficientSection (U : Opens N) :
    S (constantImage (⟨f, hf.continuous⟩ : C(M, N)) P 1).obj U →+ HolomorphicModule.onOpen (holomorphicFirstDirectImage hf) U :=
  coefficientSections (holomorphicFunctionsMap hf).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (injectiveResolution (holomorphicAdditiveSheaf E M)) (constantToHolomorphic E M c) U

theorem localCoefficientSection_res (e : V ≤ U)
    (s : S (constantImage (⟨f, hf.continuous⟩ : C(M, N)) P 1).obj U) :
    localCoefficientSection hf c V (res _ e s) =
      HolomorphicModule.restrict _ e (localCoefficientSection hf c U s) := by
  exact coefficientSections_res (holomorphicFunctionsMap hf).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (injectiveResolution (holomorphicAdditiveSheaf E M)) (constantToHolomorphic E M c) e s

theorem localCoefficientSection_top (s : S (constantImage (⟨f, hf.continuous⟩ : C(M, N)) P 1).obj ⊤) :
    localCoefficientSection hf c ⊤ s =
      moduleCohomologyZero _ (coefficientFirstToHolomorphic hf c s) := by
  exact (coefficientFirstToHolomorphic_apply hf c s).symm

end ComplexGeometry
