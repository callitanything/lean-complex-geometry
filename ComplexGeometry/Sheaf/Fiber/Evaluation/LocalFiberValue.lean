module

public import ComplexGeometry.Sheaf.Fiber.Evaluation.FiberFirstValue
public import ComplexGeometry.Sheaf.Fiber.Reduced.LocalReducedValue

/-!
# Evaluating a local section on a fiber with multiplicities
-/

@[expose] public noncomputable section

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
  {D : Opens B} (hb : b ∈ D)

def localFiberValue :
    HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D →+ Hs (fiberAdditiveSheaf hp b) 1 :=
  (evaluation (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (Trace.incl (X := TopCat.of M) (p ⁻¹' {b})) (b := b) (fun z ↦ z.property) (divisorRestrictionMap (fiberDivisorSection hp b) (p ⁻¹' {b}))).app hb

omit [T1Space B] in
theorem localFiberValue_res {V : Opens B} (j : V ≤ D) (hv : b ∈ V)
    (s : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D) :
    localFiberValue hp b hv (HolomorphicModule.restrict _ j s) =
      localFiberValue hp b (j hv) s := by
  exact (evaluation (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (Trace.incl (X := TopCat.of M) (p ⁻¹' {b})) (fun z ↦ z.property)
    (divisorRestrictionMap (fiberDivisorSection hp b) (p ⁻¹' {b}))).res j hv s

omit [T1Space B] in
theorem localFiberValue_top (s : moduleCohomology (holomorphicFirstDirectImage hp) 0) :
    localFiberValue hp b (D := ⊤) trivial (moduleCohomologyZero _ s) =
      holomorphicFirstFiberValue hp b s := by
  rfl

end ComplexGeometry
