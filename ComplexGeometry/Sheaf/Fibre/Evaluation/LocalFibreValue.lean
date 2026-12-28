module

public import ComplexGeometry.Sheaf.Fibre.Evaluation.FibreFirstValue
public import ComplexGeometry.Sheaf.Fibre.Reduced.LocalReducedValue

/-!
# Evaluating a local section on a fibre with multiplicities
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

def localFibreValue :
    HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D →+ Hs (fibreAdditiveSheaf hp b) 1 :=
  (evaluation (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (Trace.incl (X := TopCat.of M) (p ⁻¹' {b})) (b := b) (fun z ↦ z.property) (divisorRestrictionMap (fibreDivisorSection hp b) (p ⁻¹' {b}))).app hb

theorem localFibreValue_res {V : Opens B} (j : V ≤ D) (hv : b ∈ V)
    (s : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D) :
    localFibreValue hp b hv (HolomorphicModule.restrict _ j s) =
      localFibreValue hp b (j hv) s := by
  exact (evaluation (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (Trace.incl (X := TopCat.of M) (p ⁻¹' {b})) (fun z ↦ z.property)
    (divisorRestrictionMap (fibreDivisorSection hp b) (p ⁻¹' {b}))).res j hv s

theorem localFibreValue_top (s : moduleCohomology (holomorphicFirstDirectImage hp) 0) :
    localFibreValue hp b (D := ⊤) trivial (moduleCohomologyZero _ s) =
      holomorphicFirstFibreValue hp b s := by
  rfl

end ComplexGeometry
