module

import ComplexGeometry.Divisor.Structure.DivisorPushStructure
import ComplexGeometry.Sheaf.InverseImage.Germ.TraceCounit
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Divisor.Structure.DivisorFunctions

/-!
# Functions on a smooth divisor and intrinsic holomorphic functions
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open LineCocycle DirectImage

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {Z : Set M} [ChartedSpace F Z]
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : Z → M))
  {ι : Type*} {L : LineCocycle E M ι} {s : L.sections}
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, F) ∞ Z]
  (e : E ≃ₗ[ℂ] F × ℂ) (he : IsClosed Z)
  (hd : ∀ z : Z, Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) (Subtype.val : Z → M) z))

include he hd in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem LineCocycle.IsDefiningSection.exists_divisorFunctionsIso
    (hs : IsDefiningSection s Z) :
    ∃ u : divisorFunctions s Z ≅ holomorphicAdditiveSheaf F Z,
      divisorRestrictionMap s Z ≫ (BaseMap.push (Trace.incl (X := TopCat.of M) Z)).map u.hom =
        holomorphicAdditiveMap hi := by
  have hs' : IsDefiningSection s (range (Subtype.val : Z → M)) := by
    simpa only [Subtype.range_val] using hs
  obtain ⟨w, hw⟩ := hs'.exists_divisorStructureIso hi he.isClosedEmbedding_subtypeVal hd
  let i := Trace.incl (X := TopCat.of M) Z
  have : IsIso (BaseMap.adjoint i w.hom) := by
    change IsIso (BaseMap.adjoint (Trace.incl (X := TopCat.of M) Z) w.hom)
    exact isIso_adjoint_inclusion (X := TopCat.of M) Z w
  refine ⟨asIso (BaseMap.adjoint i w.hom), ?_⟩
  change (divisorQuotient s ≫ BaseMap.unit i _) ≫
    (BaseMap.push i).map (BaseMap.adjoint i w.hom) = _
  have hu := ((BaseMap.adj i).homEquiv _ _).apply_symm_apply w.hom
  rw [Adjunction.homEquiv_unit] at hu
  calc
    _ = divisorQuotient s ≫ (BaseMap.unit i (additiveSheaf (divisorStructureModule s)) ≫
        (BaseMap.push i).map (BaseMap.adjoint i w.hom)) := Category.assoc _ _ _
    _ = divisorQuotient s ≫ w.hom := congrArg (fun t ↦ divisorQuotient s ≫ t) hu
    _ = _ := hw

end ComplexGeometry
