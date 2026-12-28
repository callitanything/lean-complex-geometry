module

public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.InverseImage.Germ.SubsetRestriction

/-!
# Values of the first higher direct image on the reduced fibres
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

variable (b : N)

/-- Evaluation on the fibre with the sheaf of locally extendible functions. -/
def holomorphicFirstReducedValue :
    moduleCohomology (holomorphicFirstDirectImage hf) 0 →+
      Hs (holomorphicRestrictions E (f ⁻¹' {b})).sheaf 1 :=
  ((evaluation (holomorphicFunctionsMap hf).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (Trace.incl (X := TopCat.of M) (f ⁻¹' {b})) (b := b) (fun z ↦ z.property)
    (locallyExtends_inclusion E (f ⁻¹' {b})).restrictionMap).app (D := ⊤) trivial).comp
      (moduleCohomologyZero _).toAddMonoidHom

set_option backward.isDefEq.respectTransparency false in
theorem holomorphicFirstReducedValue_edge (x : holomorphicCohomology E M 1) :
    holomorphicFirstReducedValue hf b (holomorphicFirstEdge hf x) =
      holomorphicRestriction E (f ⁻¹' {b}) 1 x := by
  change (evaluation (holomorphicFunctionsMap hf).ringMap
    (injectiveResolution _) (Trace.incl (X := TopCat.of M) (f ⁻¹' {b}))
    (fun z ↦ z.property) (locallyExtends_inclusion E (f ⁻¹' {b})).restrictionMap).app
    (D := ⊤) trivial ((moduleCohomologyZero _) ((moduleCohomologyZero _).symm
      (DirectImage.edge (holomorphicFunctionsMap hf).ringMap (injectiveResolution _) x))) = _
  rw [AddEquiv.apply_symm_apply]
  exact DirectImage.evaluation_edge (holomorphicFunctionsMap hf).ringMap
    (injectiveResolution _) (Trace.incl (X := TopCat.of M) (f ⁻¹' {b}))
    (fun z ↦ z.property) (locallyExtends_inclusion E (f ⁻¹' {b})).restrictionMap x

end ComplexGeometry
