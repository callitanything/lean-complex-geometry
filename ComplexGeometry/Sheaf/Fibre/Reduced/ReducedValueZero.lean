module

public import ComplexGeometry.Sheaf.Fibre.Evaluation.EvaluationScalar
public import ComplexGeometry.Sheaf.Fibre.Reduced.ReducedScalar

/-!
# Evaluation at a reduced fibre kills the maximal ideal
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

variable {U : Opens N} (b : N) (hb : b ∈ U)

/-- No flatness or constancy of fibre cohomology is needed. -/
theorem localReducedValue_smul_eq_zero
    {r : HolomorphicFunction F U} (hr : r ⟨b, hb⟩ = 0)
    (s : HolomorphicModule.onOpen (holomorphicFirstDirectImage hf) U) :
    localReducedValue hf b hb (r • s) = 0 := by
  exact evaluation_smul_eq_zero (holomorphicFunctionsMap hf).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (Trace.incl (X := TopCat.of M) (f ⁻¹' {b})) (fun z ↦ z.property)
    (locallyExtends_inclusion E (f ⁻¹' {b})).restrictionMap hb r
    (reducedRestriction_smul_eq_zero hf b hb hr) s

end ComplexGeometry
