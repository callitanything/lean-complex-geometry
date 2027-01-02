module

public import ComplexGeometry.Sheaf.Coefficient.Map.LocalCoefficientSection
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicReducedValue
import ComplexGeometry.Sheaf.Coefficient.Module.ModuleCoefficientValue

/-!
# Evaluation of sections over an open set on a reduced fiber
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

set_option backward.isDefEq.respectTransparency false

variable {U V : Opens N} (b : N)

def localReducedValue (hb : b ∈ U) :
    HolomorphicModule.onOpen (holomorphicFirstDirectImage hf) U →+
      Hs (holomorphicRestrictions E (f ⁻¹' {b})).sheaf 1 :=
  (evaluation (holomorphicFunctionsMap hf).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (Trace.incl (X := TopCat.of M) (f ⁻¹' {b})) (b := b) (fun z ↦ z.property)
    (locallyExtends_inclusion E (f ⁻¹' {b})).restrictionMap).app hb

theorem localReducedValue_res (e : V ≤ U) (hb : b ∈ V)
    (s : HolomorphicModule.onOpen (holomorphicFirstDirectImage hf) U) :
    localReducedValue hf b hb (HolomorphicModule.restrict _ e s) =
      localReducedValue hf b (e hb) s := by
  exact (evaluation (holomorphicFunctionsMap hf).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (Trace.incl (X := TopCat.of M) (f ⁻¹' {b})) (fun z ↦ z.property)
    (locallyExtends_inclusion E (f ⁻¹' {b})).restrictionMap).res e hb s

theorem localReducedValue_top
    (s : moduleCohomology (holomorphicFirstDirectImage hf) 0) :
    localReducedValue hf b (U := ⊤) trivial (moduleCohomologyZero _ s) =
      holomorphicFirstReducedValue hf b s := by
  rfl

variable {P : Type} [AddCommGroup P] (c : P →+ ℂ)

theorem localReducedValue_localCoefficientSection [T2Space M] (hproper : IsProperMap f)
    (hb : b ∈ U) (s : S (constantImage (⟨f, hf.continuous⟩ : C(M, N)) P 1).obj U) :
    localReducedValue hf b hb (localCoefficientSection hf c U s) =
      Sheaf.H.map (constantToRestrictions E (f ⁻¹' {b}) c) 1
        (constantValue (⟨f, hf.continuous⟩ : C(M, N)) (injectiveResolution (GX (TopCat.of M) P))
          hproper b hb s) := by
  let i := Trace.incl (X := TopCat.of M) (f ⁻¹' {b})
  have hk : constantToHolomorphic E M c ≫ (locallyExtends_inclusion E (f ⁻¹' {b})).restrictionMap =
      BaseMap.constant i P ≫ (BaseMap.push i).map (constantToRestrictions E (f ⁻¹' {b}) c) := by
    ext U s
    rfl
  exact evaluation_coefficientSections (holomorphicFunctionsMap hf).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (injectiveResolution (holomorphicAdditiveSheaf E M)) (constantToHolomorphic E M c)
    (injectiveResolution (GX (TopCat.of M) P)) hproper b
    (locallyExtends_inclusion E (f ⁻¹' {b})).restrictionMap
    (constantToRestrictions E (f ⁻¹' {b}) c) hk hb s

end ComplexGeometry
