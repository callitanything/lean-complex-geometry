module

public import ComplexGeometry.Sheaf.Fiber.Evaluation.FiberFirstValue
public import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientFirstToHolomorphic
public import ComplexGeometry.Sheaf.Coefficient.Module.ModuleCoefficientValue

/-!
# The coefficient map commutes with evaluation before reduction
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

attribute [local instance] push_leftExact push_additive enough has_ext

variable [T2Space M] (hproper : IsProperMap p)

set_option backward.isDefEq.respectTransparency false in
omit [T1Space B] in
theorem holomorphicFirstFiberValue_coefficientFirstToHolomorphic
    {P : Type} [AddCommGroup P] (c : P →+ ℂ)
    (s : S (constantImage (⟨p, hp.continuous⟩ : C(M, B)) P 1).obj ⊤) :
    holomorphicFirstFiberValue hp b (coefficientFirstToHolomorphic hp c s) =
      Sheaf.H.map (constantToFiber hp b c) 1
        (constantValue (⟨p, hp.continuous⟩ : C(M, B)) (injectiveResolution (GX (TopCat.of M) P))
          hproper b (U := ⊤) trivial s) := by
  let i := Trace.incl (X := TopCat.of M) (p ⁻¹' {b})
  have hk : constantToHolomorphic E M c ≫ divisorRestrictionMap (fiberDivisorSection hp b) (p ⁻¹' {b}) =
      BaseMap.constant i P ≫ (BaseMap.push i).map (constantToFiber hp b c) :=
    constantToDivisor_square (fiberDivisorSection hp b) (p ⁻¹' {b}) c
  change (evaluation (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M))) i
    (fun z ↦ z.property) (divisorRestrictionMap (fiberDivisorSection hp b) (p ⁻¹' {b}))).app
    (D := ⊤) trivial (moduleCohomologyZero _ (coefficientFirstToHolomorphic hp c s)) = _
  erw [coefficientFirstToHolomorphic_apply]
  exact evaluation_coefficientSections (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (injectiveResolution (holomorphicAdditiveSheaf E M)) (constantToHolomorphic E M c)
    (injectiveResolution (GX (TopCat.of M) P)) hproper b
    (divisorRestrictionMap (fiberDivisorSection hp b) (p ⁻¹' {b}))
    (constantToFiber hp b c) hk (show b ∈ (⊤ : Opens B) from Set.mem_univ b) s

omit [T1Space B] in
theorem holomorphicFirstFiberValue_integralFirstToHolomorphic
    (s : integralFirstSections (⟨p, hp.continuous⟩ : C(M, B)) ⊤) :
    holomorphicFirstFiberValue hp b (integralFirstToHolomorphic hp s) =
      Sheaf.H.map (constantToFiber hp b (Int.castRingHom ℂ).toAddMonoidHom) 1
        (integralFirstValue (⟨p, hp.continuous⟩ : C(M, B)) hproper b (U := ⊤) trivial s) := by
  exact holomorphicFirstFiberValue_coefficientFirstToHolomorphic hp b hproper _ s

end ComplexGeometry
