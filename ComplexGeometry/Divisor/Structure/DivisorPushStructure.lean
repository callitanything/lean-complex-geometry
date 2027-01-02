module

import ComplexGeometry.Divisor.Hypersurface.Sequence
import ComplexGeometry.Fibration.DirectImage.TrivialPullbackUnit
public import ComplexGeometry.Divisor.Restriction.DivisorQuotientMap
public import ComplexGeometry.Divisor.DefiningSection.Basic

/-!
# The quotient by a defining section and the direct image of functions
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open LineCocycle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M Z : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace Z] [ChartedSpace F Z] {i : Z → M}
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ i)
  {ι : Type*} {L : LineCocycle E M ι} {s : L.sections}
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, F) ∞ Z]
  (e : E ≃ₗ[ℂ] F × ℂ) (he : Topology.IsClosedEmbedding i)
  (hd : ∀ z, Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) i z))

include he hd in
set_option backward.isDefEq.respectTransparency false in
theorem LineCocycle.IsDefiningSection.exists_divisorStructureIso
    (hs : IsDefiningSection s (range i)) :
    ∃ u : additiveSheaf (divisorStructureModule s) ≅
      (BaseMap.push (TopCat.ofHom ⟨i, hi.continuous⟩)).obj (holomorphicAdditiveSheaf F Z),
      divisorQuotient s ≫ u.hom = holomorphicAdditiveMap hi := by
  let A := (SheafOfModules.toSheaf (holomorphicStructureSheaf E M)).mapIso
    (hs.divisorModuleIso (trivial E M) hi he hd)
  let B := (BaseMap.push (TopCat.ofHom ⟨i, hi.continuous⟩)).mapIso
    ((SheafOfModules.toSheaf (holomorphicStructureSheaf F Z)).mapIso (trivialModuleIso F Z))
  have hproj : additiveSheafMap (divisorProjection s (trivial E M)) ≫ A.hom =
      additiveSheafMap ((trivial E M).pullbackUnit hi) := by
    change (SheafOfModules.toSheaf (holomorphicStructureSheaf E M)).map
        (divisorProjection s (trivial E M)) ≫
      (SheafOfModules.toSheaf (holomorphicStructureSheaf E M)).map
        (hs.divisorModuleIso (trivial E M) hi he hd).hom = _
    rw [← Functor.map_comp, hs.divisorProjection_comp_divisorModuleIso_hom]
  refine ⟨A ≪≫ B, ?_⟩
  change (additiveSheafMap (trivialModuleIso E M).inv ≫
    additiveSheafMap (divisorProjection s (trivial E M))) ≫ (A.hom ≫ B.hom) = _
  calc
    _ = additiveSheafMap (trivialModuleIso E M).inv ≫
          ((additiveSheafMap (divisorProjection s (trivial E M)) ≫ A.hom) ≫ B.hom) := by
            simp only [Category.assoc]
    _ = additiveSheafMap (trivialModuleIso E M).inv ≫
          (additiveSheafMap ((trivial E M).pullbackUnit hi) ≫ B.hom) := by rw [hproj]
    _ = holomorphicAdditiveMap hi := trivialPullbackUnit hi

end ComplexGeometry
