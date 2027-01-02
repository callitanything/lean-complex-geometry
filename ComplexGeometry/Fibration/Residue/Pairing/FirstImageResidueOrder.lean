module

import ComplexGeometry.Fibration.Residue.Pairing.ResidueUnit
import ComplexGeometry.Fibration.Parameter.ParameterMultiplicity
import ComplexGeometry.Fibration.Residue.Pairing.FirstImageResidueTest
public import ComplexGeometry.Fibration.Residue.Pairing.FirstImageResidue

/-!
# An order criterion for the first image residue to be an isomorphism
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

open CategoryTheory Limits Opposite

namespace LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {s : L.sections}
  {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hf : ∀ b, ((p ∘ j) ⁻¹' {b}).Finite)
  (η : (canonicalLine E M).sections)

namespace IsDefiningSection

theorem exists_principalPartsTrace_ne_zero_iff (b : B) :
    (∃ (U : Opens B) (hb : b ∈ U)
      (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)),
        (show (canonicalLine ℂ B).sectionsOn U from
          (principalPartsTrace hj hs e he hd hp hpr hf η).val.app (op U) v).val ⟨b,hb⟩ ≠ 0) ↔
    ∃ x, (p ∘ j) x = b ∧
      ((canonicalLine E M).pullback hj).vanishingOrder ((canonicalLine E M).pullbackSections hj η) x <
        localMultiplicity (p ∘ j) x :=
  exists_residueTraceOn_ne_zero_iff e hp s hj (fun y ↦ (hs.zero_iff (j y)).mpr (mem_range_self y)) hd
    (fun y ↦ hs.transverse (j y) ((hs.zero_iff (j y)).mpr (mem_range_self y)))
    (hpr.isClosedMap.comp he.isClosedMap) hf η

/-- A local test using the full pullback of the base point on
the horizontal curve, allowing nilpotents in this finite fiber. -/
theorem exists_principalPartsTrace_ne_zero_iff_not_divisible (b : B) :
    (∃ (U : Opens B) (hb : b ∈ U)
      (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)),
        (show (canonicalLine ℂ B).sectionsOn U from
          (principalPartsTrace hj hs e he hd hp hpr hf η).val.app (op U) v).val ⟨b,hb⟩ ≠ 0) ↔
    ∃ x, (p ∘ j) x = b ∧
      ¬ ∃ g : D → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g x ∧ ∀ᶠ y in 𝓝 x,
        (canonicalLine E M).coeff η.val (j x) (j y) = g y * curveParameter b (p (j y)) := by
  rw [exists_principalPartsTrace_ne_zero_iff]
  refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
  exact vanishingOrder_lt_localMultiplicity_iff ((canonicalLine E M).pullback hj)
    ((canonicalLine E M).pullbackSections hj η) ((hp.comp hj) x) (hf b) hx

variable [T2Space M] (hgen : Epi (principalPartsBoundary hj hs he hd hp))
variable {κ : Type*} {R : LineCocycle ℂ B κ} (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

include φ in
theorem isIso_firstImageResidue_iff_order :
    IsIso (firstImageResidue hj hs e he hd hp hpr hf η hgen) ↔
    ∀ b, ∃ x, (p ∘ j) x = b ∧
      ((canonicalLine E M).pullback hj).vanishingOrder ((canonicalLine E M).pullbackSections hj η) x <
        localMultiplicity (p ∘ j) x := by
  rw [isIso_firstImageResidue_iff hj hs e he hd hp hpr hf η hgen φ]
  exact forall_congr' (exists_principalPartsTrace_ne_zero_iff hj hs e he hd hp hpr hf η)

include φ in
theorem existsUnique_firstImageResidue_of_order
    (hv : IsZero (higherDirectImage hp L.moduleSheaf 1))
    (ht : ∀ b, ∃ x, (p ∘ j) x = b ∧
      ((canonicalLine E M).pullback hj).vanishingOrder ((canonicalLine E M).pullbackSections hj η) x <
        localMultiplicity (p ∘ j) x) :
    ∃! ψ : holomorphicFirstDirectImage hp ≅ (canonicalLine ℂ B).moduleSheaf,
      principalPartsBoundary hj hs he hd hp ≫ ψ.hom =
        principalPartsTrace hj hs e he hd hp hpr hf η :=
  existsUnique_firstImageResidue hj hs e he hd hp hpr hf η
    (epi_principalPartsBoundary hj hs he hd hp hv) φ
    (fun b ↦ (exists_principalPartsTrace_ne_zero_iff hj hs e he hd hp hpr hf η b).mpr (ht b))

end IsDefiningSection

end LineCocycle

end ComplexGeometry
