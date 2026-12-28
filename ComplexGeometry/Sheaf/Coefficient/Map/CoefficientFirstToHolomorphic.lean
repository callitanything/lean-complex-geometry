module

public import ComplexGeometry.Sheaf.Coefficient.Module.ModuleCoefficientSections
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections
public import ComplexGeometry.Sheaf.Constant.Holomorphic.Basic

/-!
# The map from constant coefficients to holomorphic sections in degree one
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

/-- The map on global sections induced by the derived coefficient map. -/
def coefficientFirstToHolomorphic :
    S (constantImage (⟨f, hf.continuous⟩ : C(M, N)) P 1).obj ⊤ →+
      moduleCohomology (holomorphicFirstDirectImage hf) 0 :=
  (moduleCohomologyZero _).symm.toAddMonoidHom.comp
    (coefficientSections (holomorphicFunctionsMap hf).ringMap
      (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
      (injectiveResolution (holomorphicAdditiveSheaf E M)) (constantToHolomorphic E M c) ⊤)

theorem coefficientFirstToHolomorphic_apply
    (s : S (constantImage (⟨f, hf.continuous⟩ : C(M, N)) P 1).obj ⊤) :
    moduleCohomologyZero _ (coefficientFirstToHolomorphic hf c s) =
      coefficientSections (holomorphicFunctionsMap hf).ringMap
        (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
        (injectiveResolution (holomorphicAdditiveSheaf E M)) (constantToHolomorphic E M c) ⊤ s := by
  exact (moduleCohomologyZero _).apply_symm_apply _

abbrev integralFirstToHolomorphic :
    integralFirstSections (⟨f, hf.continuous⟩ : C(M, N)) ⊤ →+
      moduleCohomology (holomorphicFirstDirectImage hf) 0 :=
  coefficientFirstToHolomorphic hf (Int.castRingHom ℂ).toAddMonoidHom

end ComplexGeometry
