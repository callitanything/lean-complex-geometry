module

public import ComplexGeometry.Fibration.Residue.Pairing.FirstImageResidue
public import ComplexGeometry.LineBundle.Morphism.LineImageTest

/-!
# Testing the descended residue on local principal parts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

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

variable [T2Space M] (hgen : Epi (principalPartsBoundary hj hs e he hd hp))
variable {κ : Type*} {R : LineCocycle ℂ B κ} (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

include φ in
theorem isIso_firstImageResidue_iff :
    IsIso (firstImageResidue hj hs e he hd hp hpr hf η hgen) ↔
    ∀ b : B, ∃ (U : Opens B) (hb : b ∈ U)
      (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)),
        (show (canonicalLine ℂ B).sectionsOn U from
          (principalPartsTrace hj hs e he hd hp hpr hf η).val.app (op U) v).val ⟨b,hb⟩ ≠ 0 := by
  rw [isIso_iff_exists_ne_zero_app φ (principalPartsBoundary hj hs e he hd hp),
    principalPartsBoundary_comp_firstImageResidue]
  rfl

include hgen φ in
theorem existsUnique_firstImageResidue
    (ht : ∀ b : B, ∃ (U : Opens B) (hb : b ∈ U)
      (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)),
        (show (canonicalLine ℂ B).sectionsOn U from
          (principalPartsTrace hj hs e he hd hp hpr hf η).val.app (op U) v).val ⟨b,hb⟩ ≠ 0) :
    ∃! ψ : holomorphicFirstDirectImage hp ≅ (canonicalLine ℂ B).moduleSheaf,
      principalPartsBoundary hj hs e he hd hp ≫ ψ.hom =
        principalPartsTrace hj hs e he hd hp hpr hf η := by
  have := (isIso_firstImageResidue_iff hj hs e he hd hp hpr hf η hgen φ).mpr ht
  refine ⟨asIso (firstImageResidue hj hs e he hd hp hpr hf η hgen),
    principalPartsBoundary_comp_firstImageResidue hj hs e he hd hp hpr hf η hgen, ?_⟩
  intro ψ hψ
  exact CategoryTheory.Iso.ext (firstImageResidue_unique hj hs e he hd hp hpr hf η hgen _ hψ)

end IsDefiningSection

end LineCocycle

end ComplexGeometry
