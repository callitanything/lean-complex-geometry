module

public import ComplexGeometry.Sheaf.Fiber.Structure.Additive
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue

/-!
# Evaluating a section of the first direct image on the full analytic fiber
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

def holomorphicFirstFiberValue :
    moduleCohomology (holomorphicFirstDirectImage hp) 0 →+
      Hs (fiberAdditiveSheaf hp b) 1 :=
  ((evaluation (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (Trace.incl (X := TopCat.of M) (p ⁻¹' {b})) (b := b) (fun z ↦ z.property)
    (divisorRestrictionMap (fiberDivisorSection hp b) (p ⁻¹' {b}))).app (D := ⊤) trivial).comp
      (moduleCohomologyZero _).toAddMonoidHom

set_option backward.isDefEq.respectTransparency false in
omit [T1Space B] in
theorem holomorphicFirstFiberValue_edge (x : holomorphicCohomology E M 1) :
    holomorphicFirstFiberValue hp b (holomorphicFirstEdge hp x) =
      holomorphicFiberRestriction hp b 1 x := by
  change (evaluation (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution _) (Trace.incl (X := TopCat.of M) (p ⁻¹' {b}))
    (fun z ↦ z.property) (divisorRestrictionMap (fiberDivisorSection hp b) (p ⁻¹' {b}))).app
    (D := ⊤) trivial ((moduleCohomologyZero _) ((moduleCohomologyZero _).symm
      (DirectImage.edge (holomorphicFunctionsMap hp).ringMap (injectiveResolution _) x))) = _
  rw [AddEquiv.apply_symm_apply]
  exact DirectImage.evaluation_edge (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution _) (Trace.incl (X := TopCat.of M) (p ⁻¹' {b}))
    (fun z ↦ z.property) (divisorRestrictionMap (fiberDivisorSection hp b) (p ⁻¹' {b})) x

end ComplexGeometry
