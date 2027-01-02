module

import ComplexGeometry.Divisor.Hypersurface.Sequence
public import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
public import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import ComplexGeometry.Curve.Point.Kernel
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.LineBundle.Pullback.PullbackUnit
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The principal parts sequence of a smooth divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

namespace LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι} (s : L.sections)

/-- Multiplication by the equation of the divisor, with source
the structure sheaf. -/
def principalPartsInclusion :
    SheafOfModules.unit (holomorphicStructureSheaf E M) ⟶ L.moduleSheaf :=
  (trivialModuleIso E M).inv ≫ L.dualTensor.moduleIso.inv ≫ (contractSection s L).moduleMap

theorem principalPartsInclusion_apply {U : Opens M} (g : HolomorphicFunction E U) (x : U) :
    ((principalPartsInclusion s).val.app (op U) g : L.sectionsOn U).val x =
      s.val x.val * g x := by
  change ((contractSection s L).mapOn U
    (L.dualTensor.symm.hom.mapOn U ((trivialModuleIso E M).inv.val.app (op U) g))).val x = _
  erw [Hom.mapOn_apply, contractSection_apply, Hom.mapOn_apply, Iso.symm_hom_apply,
    trivialModuleIso_inv_apply]
  change _ * ((1 : ℂ)⁻¹ * _) = _
  rw [inv_one, one_mul]

variable {F : Type*} {D : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace D] [ChartedSpace F D] {j : D → M} (hj : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ j)
  {s : L.sections} (hs : IsDefiningSection s (range j))

namespace IsDefiningSection

include hs

theorem principalPartsInclusion_comp_pullbackUnit :
    principalPartsInclusion s ≫ L.pullbackUnit hj = 0 := by
  rw [principalPartsInclusion, Category.assoc, Category.assoc,
    hs.contractSection_comp_pullbackUnit L hj, comp_zero, comp_zero]

/-- The right hand term is the direct image of the line restricted
to the hypersurface, with multiplicity one. -/
def principalPartsSequence :
    ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M)) :=
  ShortComplex.mk _ _ (hs.principalPartsInclusion_comp_pullbackUnit hj)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ D]
  (e : E ≃ₗ[ℂ] F × ℂ) (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) j y))

include he hd in
theorem shortExact_principalPartsSequence : (hs.principalPartsSequence hj).ShortExact := by
  let φ : hs.restrictionSequence L hj ≅ hs.principalPartsSequence hj :=
    ShortComplex.isoMk (L.dualTensor.moduleIso ≪≫ trivialModuleIso E M)
      (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _)
      (by
        change (L.dualTensor.moduleIso.hom ≫ (trivialModuleIso E M).hom) ≫
          principalPartsInclusion s = (contractSection s L).moduleMap ≫ 𝟙 _
        simp [principalPartsInclusion])
      (by
        change 𝟙 _ ≫ L.pullbackUnit hj = L.pullbackUnit hj ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id])
  exact ShortComplex.shortExact_of_iso φ (hs.shortExact_restrictionSequence L hj he hd)

end IsDefiningSection

end LineCocycle

end ComplexGeometry
