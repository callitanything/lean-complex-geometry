module

public import ComplexGeometry.Sheaf.Fibre.Structure.Additive
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue

/-!
# Evaluating a section of the first direct image on the full analytic fibre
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

def holomorphicFirstFibreValue :
    moduleCohomology (holomorphicFirstDirectImage hp) 0 →+
      Hs (fibreAdditiveSheaf hp b) 1 :=
  ((evaluation (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (Trace.incl (X := TopCat.of M) (p ⁻¹' {b})) (b := b) (fun z ↦ z.property)
    (divisorRestrictionMap (fibreDivisorSection hp b) (p ⁻¹' {b}))).app (D := ⊤) trivial).comp
      (moduleCohomologyZero _).toAddMonoidHom

set_option backward.isDefEq.respectTransparency false in
theorem holomorphicFirstFibreValue_edge (x : holomorphicCohomology E M 1) :
    holomorphicFirstFibreValue hp b (holomorphicFirstEdge hp x) =
      holomorphicFibreRestriction hp b 1 x := by
  change (evaluation (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution _) (Trace.incl (X := TopCat.of M) (p ⁻¹' {b}))
    (fun z ↦ z.property) (divisorRestrictionMap (fibreDivisorSection hp b) (p ⁻¹' {b}))).app
    (D := ⊤) trivial ((moduleCohomologyZero _) ((moduleCohomologyZero _).symm
      (DirectImage.edge (holomorphicFunctionsMap hp).ringMap (injectiveResolution _) x))) = _
  rw [AddEquiv.apply_symm_apply]
  exact DirectImage.evaluation_edge (holomorphicFunctionsMap hp).ringMap
    (injectiveResolution _) (Trace.incl (X := TopCat.of M) (p ⁻¹' {b}))
    (fun z ↦ z.property) (divisorRestrictionMap (fibreDivisorSection hp b) (p ⁻¹' {b})) x

end ComplexGeometry
