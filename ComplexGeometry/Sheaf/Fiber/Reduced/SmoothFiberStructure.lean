module

public import ComplexGeometry.Fibration.RegularFiber.RegularFiberDivisor
public import ComplexGeometry.Divisor.Restriction.DivisorTraceIso
public import ComplexGeometry.Sheaf.Fiber.Evaluation.LocalFiberValue

/-!
# The structure sheaf of a regular fiber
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
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F ↥(p ⁻¹' {b})]
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b}) → M))
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {b})]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hi' : ∀ z : ↥(p ⁻¹' {b}), Injective
    (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) (Subtype.val : ↥(p ⁻¹' {b}) → M) z))

include e hd hi'

theorem exists_fiberAdditiveSheafIso :
    ∃ u : fiberAdditiveSheaf hp b ≅ holomorphicAdditiveSheaf F ↥(p ⁻¹' {b}),
      divisorRestrictionMap (fiberDivisorSection hp b) (p ⁻¹' {b}) ≫
        (BaseMap.push (Trace.incl (X := TopCat.of M) (p ⁻¹' {b}))).map u.hom = holomorphicAdditiveMap hi := by
  exact (isDefiningSection_fiberDivisorSection hp b hd).exists_divisorFunctionsIso
    hi e (isClosed_singleton.preimage hp.continuous) hi'

end ComplexGeometry
